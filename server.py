"""과목별 카드 시험 - 온라인 서버 (파이썬 3 기본 기능만 사용, 설치 불필요)
실행: python server.py  ->  브라우저에서 http://localhost:8000
배포 서비스(Render 등)에서는 PORT 환경변수를 자동으로 사용합니다.
계정: users.json 의 계정을 서버가 켜질 때마다 불러옵니다 (make_users.py 로 추가/수정).
로그인: users.json 이 없고 계정도 없을 때만, 처음 실행하면 관리자(admin) 계정이 만들어지고 비밀번호가 화면에 나옵니다.
(ADMIN_PASSWORD 환경변수로 직접 정할 수도 있어요.) 나머지 계정은 관리자가 화면에서 만듭니다.
문제는 cards.json 이 기준입니다. 내 컴퓨터에서 '문제 관리' 화면으로 고치면 cards.json 에 자동 저장되고,
그 파일을 GitHub에 올리면 인터넷 서버에도 반영됩니다. (메모장으로 직접 고쳐도 됩니다.)
답안 기록은 DATA_DIR(기본: 이 폴더)의 exam.db(SQLite)의 answers 표에 쌓입니다.
"""
import asyncio, base64, hashlib, hmac, html, json, os, random, re, secrets, sqlite3, struct, time, unicodedata
from html.parser import HTMLParser
from pathlib import Path

HERE = Path(__file__).parent
GUID = b"258EAFA5-E914-47DA-95CA-C5AB0DC85B11"
CHARS = ["멍멍", "나비", "삐리", "구름이", "곰돌", "토순", "개굴", "여우", "판다", "꿀꿀", "삐약", "뚝뚝", "둥둥", "버섯돌이", "콕콕", "우주", "미어캣"]
DEFAULT = {"미술": ["표현영역 3~4학년군 가치태도", "감상영역 5~6학년군 지식이해"], "체육": [], "음악": []}
MAX_PLAYERS = 4

DATA_DIR = Path(os.environ.get("DATA_DIR", HERE))  # 배포 시 영구 디스크 경로를 여기에 지정
DATA_DIR.mkdir(parents=True, exist_ok=True)
db = sqlite3.connect(DATA_DIR / "exam.db")
db.execute("CREATE TABLE IF NOT EXISTS answers(ts REAL, room TEXT, nick TEXT, subject TEXT, question TEXT, answer TEXT)")
try:
    db.execute("ALTER TABLE answers ADD COLUMN user_id INTEGER")
except sqlite3.OperationalError:
    pass
db.execute("CREATE TABLE IF NOT EXISTS users(id INTEGER PRIMARY KEY, username TEXT UNIQUE, pw TEXT, "
           "nick TEXT UNIQUE, char TEXT, admin INTEGER DEFAULT 0)")
db.execute("CREATE TABLE IF NOT EXISTS sessions(token TEXT PRIMARY KEY, uid INTEGER, ts REAL)")
for col in ("sid TEXT", "wrong INTEGER"):
    try:
        db.execute("ALTER TABLE answers ADD COLUMN " + col)
    except sqlite3.OperationalError:
        pass
db.execute("CREATE TABLE IF NOT EXISTS favorites(user_id INTEGER, subject TEXT, question TEXT, "
           "PRIMARY KEY(user_id, subject, question))")
db.execute("CREATE TABLE IF NOT EXISTS past(file TEXT, uid INTEGER, started TEXT, date TEXT, idx INTEGER, "
           "subject TEXT, question TEXT, answer TEXT, correct TEXT, wrong INTEGER)")
db.execute("CREATE TABLE IF NOT EXISTS subjects(name TEXT PRIMARY KEY)")
db.execute("CREATE TABLE IF NOT EXISTS cards(id INTEGER PRIMARY KEY, subject TEXT, text TEXT, answer TEXT)")
try:
    db.execute("ALTER TABLE cards ADD COLUMN answer TEXT")
except sqlite3.OperationalError:
    pass
try:
    db.execute("ALTER TABLE answers ADD COLUMN correct TEXT")
except sqlite3.OperationalError:
    pass
SESSION_SEC = 30 * 86400
MODELS = {}  # 모형 암기 모드 자료: {과목: [{"name", "steps":[{"name","details"}]}]}  (models.json)
LEVELS = 5


def load_models():
    MODELS.clear()
    f = HERE / "models.json"
    if f.exists():
        for m in json.loads(f.read_text("utf-8")):
            if m.get("steps"):
                MODELS.setdefault(m["subject"], []).append({"name": m["name"], "steps": [
                    {"name": s["name"], "details": s.get("details", [])} for s in m["steps"]]})


def norm(x):
    x = re.sub(r"[\s·ㆍ.,:;()\[\]\-~]", "", str(x)).lower()
    return x[:-2] if x.endswith("하기") else x


_STOP = {"및", "또는", "등", "중", "후", "전", "위한", "통한", "대한", "관한"}
_GEN = {"학습", "활동", "수업", "내용", "과정", "방법", "단계", "관련"}
_SUF = sorted(["하기", "하는", "하고", "하여", "시키기", "에서", "으로", "의", "을", "를", "은", "는", "이", "가", "과", "와", "에", "로", "도", "만"],
              key=len, reverse=True)


def _stem(tok):
    for sf in _SUF:
        if tok.endswith(sf) and len(tok) - len(sf) >= 2:
            return tok[:-len(sf)], sf
    return tok, ""


def cloze_step(name, level, ctx=None, title=""):
    """단계 이름 하나를 키워드 빈칸으로 만든다. 반환: (조각 목록[str | {"b":글자수}], [(정답, 접미사 붙인 정답)])
    2단계: 단계마다 핵심 단어 1개(짧은 빈칸). 3단계: 핵심 단어를 더 많이, 붙어 있는 단어는 한 칸으로 묶어 길게."""
    toks = [(m.start(), m.end(), m.group()) for m in re.finditer(r"\S+", name)]
    cand = []  # (토큰 번호, 점수, 어간 길이)
    info = {}
    for k, (a, b, t) in enumerate(toks):
        if t in _STOP or not re.fullmatch(r"[가-힣A-Za-z0-9]+", t):
            continue
        st, sf = _stem(t)
        if len(st) < 2 or re.fullmatch(r"[0-9]+", st):
            continue
        info[k] = (st, sf)
        sc = len(st) - (3 if st in _GEN else 0) - (2 if st.endswith("적") or st in title else 0) - (1 if ctx and ctx.get(st, 0) > 1 else 0)
        cand.append((k, sc))
    if not cand:
        return [name], []
    c = len(cand)
    want = (1 if c <= 3 else 2) if level == 2 else (1 if c == 1 else max(2, -(-c * 3 // 4)))
    want = min(want, len(cand))
    order = sorted(cand, key=lambda c: (-c[1], c[0]))
    sel = []
    if level == 2:  # 2단계는 빈칸끼리 붙지 않게 고른다
        for k, _ in order:
            if len(sel) < want and all(abs(k - j) > 1 for j in sel):
                sel.append(k)
        if not sel:
            sel = [order[0][0]]
    else:
        sel = [k for k, _ in order[:want]]
    sel.sort()
    # 3단계: 붙어 있는 선택 토큰은 한 칸으로 묶는다 / 단어 하나짜리 단계는 접미사까지 통째로 가린다
    groups, whole = [], len(cand) == 1 and level == 3
    for k in sel:
        if groups and groups[-1][-1] == k - 1 and level == 3:
            groups[-1].append(k)
        else:
            groups.append([k])
    segs, ans, pos = [], [], 0
    for g in groups:
        k0, k1 = g[0], g[-1]
        a = toks[k0][0]
        st1, sf1 = info[k1]
        end = toks[k1][1] if whole else toks[k1][1] - len(sf1)
        full = name[a:end]
        alt = name[a:toks[k1][1]]
        segs.append(name[pos:a])
        segs.append({"b": len(full.replace(" ", ""))})
        ans.append((full, alt))
        pos = end
    segs.append(name[pos:])
    return [x for x in segs if x != ""], ans


def model_item(sb, md, level):
    """모형 하나를 문제로 만든다. 'pub' 은 화면에 보내도 되는 부분(정답 제외)."""
    steps, n = md["steps"], len(md["steps"])
    it = {"subject": sb, "text": "[모형] " + md["name"], "level": level, "model": md}
    pub = {"kind": "model", "level": level, "subject": sb, "text": it["text"], "name": md["name"], "n": n}
    if level == 1:
        chips = [x["name"] for x in steps]
        for _ in range(6):
            random.shuffle(chips)
            if [norm(c) for c in chips] != [norm(x["name"]) for x in steps]:
                break
        pub["chips"] = chips
    elif level in (2, 3):
        ctx = {}
        for x in steps:
            for w in {_stem(t)[0] for t in x["name"].split()}:
                ctx[w] = ctx.get(w, 0) + 1
        cl = [cloze_step(x["name"], level, ctx, md["name"]) for x in steps]
        pub["cloze"] = [c[0] for c in cl]
        it["blanks"] = [a for c in cl for a in c[1]]
        pub["nb"] = len(it["blanks"])
    it["pub"] = pub
    return it


def _ans(text):
    try:
        a = json.loads(text) if text else []
    except ValueError:
        a = []
    return a if isinstance(a, list) else []


def grade(q, text):
    """자동 채점: 레벨 1·3·4·5 는 단계마다, 레벨 2 는 빈칸마다 맞았는지 [True/False, ...]"""
    steps, lv, a = q["model"]["steps"], q["level"], _ans(text)
    nm = lambda i: norm(steps[i]["name"])
    if lv == 1:
        chips = q["pub"]["chips"]
        return [i < len(a) and isinstance(a[i], int) and 0 <= a[i] < len(chips) and norm(chips[a[i]]) == nm(i)
                for i in range(len(steps))]
    if lv in (2, 3):
        return [j < len(a) and isinstance(a[j], str) and norm(a[j]) in (norm(x), norm(y)) for j, (x, y) in enumerate(q["blanks"])]
    out = []
    for i in range(len(steps)):
        v = a[i] if i < len(a) else ""
        v = v.get("n", "") if isinstance(v, dict) else v
        out.append(isinstance(v, str) and norm(v) == nm(i))
    return out


def readable(q, text):
    """DB·기록 파일에 남길 사람이 읽는 답안"""
    steps, lv, a = q["model"]["steps"], q["level"], _ans(text)
    pre = f"[레벨{lv}] "
    if lv == 1:
        chips = q["pub"]["chips"]
        return pre + " → ".join(f"{i + 1}.{chips[x]}" for i, x in enumerate(a) if isinstance(x, int) and 0 <= x < len(chips))
    if lv in (2, 3):
        return pre + ", ".join(f"빈칸{j + 1}: {v}" for j, v in enumerate(a))
    parts = []
    for i, v in enumerate(a):
        if isinstance(v, dict):
            parts.append(f"{i + 1}.{v.get('n', '')}" + (f" ({v.get('d')})" if v.get("d") else ""))
        else:
            parts.append(f"{i + 1}.{v}")
    return pre + " / ".join(parts)


def correct_text(q):
    if q["level"] in (2, 3):
        return ", ".join(f"빈칸{j + 1}: {x}" for j, (x, _) in enumerate(q["blanks"])) + "  ※ " + " / ".join(
            f"{i + 1}.{x['name']}" for i, x in enumerate(q["model"]["steps"]))
    return " / ".join(f"{i + 1}.{x['name']}" + (f" [{'; '.join(x['details'])}]" if q["level"] == 5 and x["details"] else "")
                      for i, x in enumerate(q["model"]["steps"]))


def card_grade(correct, text):
    """내체표 채점: 정답과 내 답을 '/' 또는 줄바꿈으로 나눠, 띄어쓰기·순서와 상관없이 글자가 같은지 비교한다."""
    cut = lambda t: [x.strip() for x in re.split(r"[/\n]+", str(t or "")) if x.strip()]
    key = lambda x: re.sub(r"[\s·ㆍ,.、\-~]+", "", unicodedata.normalize("NFC", x)).lower()
    right = cut(correct)
    if not right:
        return None
    pool = {}
    for x in right:
        pool[key(x)] = pool.get(key(x), 0) + 1
    parts, ok = [], 0
    for x in cut(text):
        k = key(x)
        hit = pool.get(k, 0) > 0
        if hit:
            pool[k] -= 1
            ok += 1
        parts.append({"t": x, "ok": hit})
    missing = [x for x in right if pool.get(key(x), 0) > 0 and not pool.__setitem__(key(x), pool[key(x)] - 1)]
    return {"parts": parts, "missing": missing, "ok": ok, "n": len(right)}


_OKTAG = {"p", "div", "br", "b", "strong", "i", "em", "u", "s", "strike", "span", "table", "tbody", "thead", "tr", "td", "th",
          "colgroup", "col", "ul", "ol", "li", "h1", "h2", "h3", "sub", "sup", "hr"}
_OKCSS = {"font-size", "color", "background-color", "background", "text-align", "font-weight", "font-style", "text-decoration",
          "width", "height", "vertical-align", "line-height", "font-family", "text-indent", "padding", "border", "margin-left"}
_VOID = {"br", "col", "hr"}


class _San(HTMLParser):
    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.out, self.stack, self.skip = [], [], 0

    @staticmethod
    def css(v):
        keep = []
        for part in str(v).split(";"):
            if ":" not in part:
                continue
            k, val = part.split(":", 1)
            k, val = k.strip().lower(), val.strip()
            if k in _OKCSS and re.fullmatch(r"[#\w\s%.,()\-가-힣\"']{1,80}", val) and "url" not in val.lower() and "expression" not in val.lower():
                keep.append(f"{k}:{val}")
        return ";".join(keep)

    def handle_starttag(self, tag, attrs):
        if tag in ("script", "style"):
            self.skip += 1
            return
        if tag not in _OKTAG or self.skip:
            return
        at = ""
        for k, v in attrs:
            v = v or ""
            if k in ("colspan", "rowspan") and re.fullmatch(r"\d{1,2}", v) and tag in ("td", "th"):
                at += f' {k}="{v}"'
            elif k == "style":
                c = self.css(v)
                if c:
                    at += f' style="{html.escape(c, quote=True)}"'
        self.out.append(f"<{tag}{at}>")
        if tag not in _VOID:
            self.stack.append(tag)

    def handle_endtag(self, tag):
        if tag in ("script", "style"):
            self.skip = max(0, self.skip - 1)
            return
        if tag in self.stack and not self.skip:
            while self.stack:
                t = self.stack.pop()
                self.out.append(f"</{t}>")
                if t == tag:
                    break

    def handle_data(self, data):
        if not self.skip:
            self.out.append(html.escape(data))

    def close_all(self):
        while self.stack:
            self.out.append(f"</{self.stack.pop()}>")


def clean_html(text):
    p = _San()
    try:
        p.feed(str(text)[:400000])
        p.close()
    except Exception:
        return ""
    p.close_all()
    return "".join(p.out)[:300000]


def sha(s):
    return hashlib.sha256(s.encode()).hexdigest()


def hash_pw(pw, salt=None):
    salt = salt or os.urandom(16)
    return salt.hex() + ":" + hashlib.pbkdf2_hmac("sha256", pw.encode(), salt, 200_000).hex()


def check_pw(pw, stored):
    return hmac.compare_digest(hash_pw(pw, bytes.fromhex(stored.split(":")[0])), stored)


def user_row(uid):
    r = db.execute("SELECT id,username,nick,char,admin FROM users WHERE id=?", (uid,)).fetchone()
    return dict(zip(("id", "username", "nick", "char", "admin"), r)) if r else None


STUDY_USER = "20241025"  # 비밀의 문(개인 학습 공간)에 들어갈 수 있는 계정


def load_study():
    """study_data.json: {"영어-1주차": {"sections": {...}, "questions": [...]}}  (사진은 study_img/ 폴더)"""
    f = HERE / "study_data.json"
    return json.loads(f.read_text("utf-8")) if f.exists() else {}


async def study_img(w, path):
    """사진은 로그인한 20241025 계정만 볼 수 있다: /study_img/<이름>.jpg?k=<세션 토큰>"""
    from urllib.parse import parse_qs, urlsplit
    sp = urlsplit(path)
    name = sp.path[len("/study_img/"):]
    tok = (parse_qs(sp.query).get("k") or [""])[0]
    row = db.execute("SELECT uid FROM sessions WHERE token=? AND ts>?", (sha(tok), time.time() - SESSION_SEC)).fetchone()
    u = user_row(row[0]) if row else None
    f = HERE / "study_img" / name
    if not (u and u["username"] == STUDY_USER and re.fullmatch(r"[A-Za-z0-9_]+\.jpg", name) and f.is_file()):
        w.write(b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n")
        return
    body = f.read_bytes()
    w.write(b"HTTP/1.1 200 OK\r\nContent-Type: image/jpeg\r\nCache-Control: private, max-age=3600\r\n"
            b"Content-Length: %d\r\nConnection: close\r\n\r\n" % len(body) + body)


def authed(u):
    return json.dumps({"t": "authed", "token": u["token"], "nick": u["nick"], "char": u["char"],
                       "admin": bool(u["admin"]), "study": u.get("username") == STUDY_USER}, ensure_ascii=False)


def err_msg(msg):
    return json.dumps({"t": "error", "msg": msg}, ensure_ascii=False)


def load_cards():
    out = {n: [] for (n,) in db.execute("SELECT name FROM subjects ORDER BY rowid")}
    for sb, t in db.execute("SELECT subject,text FROM cards ORDER BY id"):
        out.setdefault(sb, []).append(t)
    return out


def sync_cards():
    """cards.json(없으면 기본 예시)이 문제의 기준이에요. 서버를 켤 때마다 DB를 이 파일 내용으로 맞춥니다."""
    f = HERE / "cards.json"
    data = json.loads(f.read_text("utf-8")) if f.exists() else DEFAULT
    db.execute("DELETE FROM cards")
    db.execute("DELETE FROM subjects")
    for sb, cs in data.items():
        db.execute("INSERT OR IGNORE INTO subjects VALUES(?)", (sb,))
        for c in cs:
            t = (c if isinstance(c, str) else c.get("text", "")).strip()
            an = "" if isinstance(c, str) else str(c.get("answer", "")).strip()
            if t:
                db.execute("INSERT INTO cards(subject,text,answer) VALUES(?,?,?)", (sb, t, an))
    pf = HERE / "cards_patch.json"  # 정답만 덮어쓰는 보조 파일: {과목: {문제: 정답}} (cards.json 은 건드리지 않아도 돼요)
    if pf.exists():
        try:
            for sb, qs in json.loads(pf.read_text("utf-8")).items():
                db.execute("INSERT OR IGNORE INTO subjects VALUES(?)", (sb,))
                for t, an in qs.items():
                    if db.execute("UPDATE cards SET answer=? WHERE subject=? AND text=?", (an, sb, t)).rowcount == 0:
                        db.execute("INSERT INTO cards(subject,text,answer) VALUES(?,?,?)", (sb, t, an))
        except (ValueError, OSError):
            pass
    db.commit()


def save_cards_file():
    """문제 관리 화면에서 고칠 때마다 cards.json 에도 자동 저장 (내 컴퓨터에서 쓸 때 GitHub에 올릴 파일)."""
    try:
        data = {n: [] for (n,) in db.execute("SELECT name FROM subjects ORDER BY rowid")}
        for sb, t, an in db.execute("SELECT subject,text,answer FROM cards ORDER BY id"):
            data.setdefault(sb, []).append({"text": t, "answer": an or ""})
        (HERE / "cards.json").write_text(json.dumps(data, ensure_ascii=False, indent=2), "utf-8")
    except OSError:
        pass


def save_users_file():
    """관리자 화면에서 계정을 바꾸면 users.json에도 바로 저장 (내 컴퓨터에서 하면 이 파일을 GitHub에 올리면 돼요)."""
    try:
        out = [{"username": un, "pw": pw, "nick": nick, "char": ch, "admin": bool(ad)}
               for un, pw, nick, ch, ad in db.execute("SELECT username,pw,nick,char,admin FROM users ORDER BY id")]
        (HERE / "users.json").write_text(json.dumps(out, ensure_ascii=False, indent=2), "utf-8")
    except OSError:
        pass


def load_users():
    f = HERE / "users.json"
    if not f.exists():
        return
    lst = json.loads(f.read_text("utf-8"))
    if lst:  # users.json 이 기준: 파일에 없는 계정은 지운다
        names = [u["username"].lower() for u in lst]
        gone = [r[0] for r in db.execute("SELECT id FROM users WHERE username NOT IN (%s)" % ",".join("?" * len(names)), names)]
        for i in gone:
            db.execute("DELETE FROM sessions WHERE uid=?", (i,))
            db.execute("DELETE FROM users WHERE id=?", (i,))
    for u in lst:
        vals = (u["pw"], u["nick"], u["char"], int(bool(u.get("admin"))))
        row = db.execute("SELECT id FROM users WHERE username=?", (u["username"].lower(),)).fetchone()
        if row:  # 캐릭터는 로그인 때 사용자가 고른 값을 덮어쓰지 않는다
            db.execute("UPDATE users SET pw=?,nick=?,admin=? WHERE id=?", (vals[0], vals[1], vals[3], row[0]))
        else:
            db.execute("INSERT INTO users(pw,nick,char,admin,username) VALUES(?,?,?,?,?)", vals + (u["username"].lower(),))
    db.commit()


def load_records():
    """GitHub에 올려 둔 기록 파일(record*.json)을 읽어서 '내 기록'과 오답 목록에 반영한다. 파일이 기준이에요."""
    db.execute("DELETE FROM past")
    found = []
    for f in HERE.rglob("record*.json"):
        if any(part.startswith(".") or part == "node_modules" for part in f.relative_to(HERE).parts):
            continue
        try:
            d = json.loads(f.read_text("utf-8"))
            row = db.execute("SELECT id FROM users WHERE username=?", (str(d["user"]).lower(),)).fetchone()
            if row and isinstance(d.get("items"), list):
                found.append((str(d.get("started") or ""), f.name, row[0], str(d.get("date") or "")[:10], d["items"]))
        except (OSError, ValueError, KeyError, TypeError):
            print("기록 파일을 읽지 못했어요:", f.name)
    found.sort()  # 오래된 것부터: 같은 문제는 나중 기록이 이긴다
    latest = {}
    for started, name, uid, date, items in found:
        for i, it in enumerate(items):
            try:
                sb, q = str(it["subject"]), str(it["question"])
                wr = int(bool(it.get("wrong")))
                db.execute("INSERT INTO past VALUES(?,?,?,?,?,?,?,?,?,?)", (name, uid, started, date, i, sb, q,
                           str(it.get("answer", "")), str(it.get("correct", "")), wr))
                latest[(uid, sb, q)] = wr
            except (KeyError, TypeError):
                pass
    for (uid, sb, q), wr in latest.items():
        if wr:
            db.execute("INSERT OR IGNORE INTO favorites VALUES(?,?,?)", (uid, sb, q))
        else:
            db.execute("DELETE FROM favorites WHERE user_id=? AND subject=? AND question=?", (uid, sb, q))
    db.commit()
    print(f"기록 파일 {len(found)}개를 불러왔어요.")


class Player:
    def __init__(self, pid, nick, char, writer, uid):
        self.id, self.nick, self.char, self.w, self.uid = pid, nick, char, writer, uid
        self.done, self.text, self.draft, self.last_msg, self.rec = False, "", "", 0.0, False


class Room:
    def __init__(self, code):
        self.code, self.players, self.host = code, {}, None
        self.phase, self.deck, self.qi, self.logged, self.sid = "lobby", [], 0, False, ""
        self.timer_on, self.timer_secs, self.deadline, self.task = False, 60, 0.0, None
        self.chat = []
        self.mode, self.level, self.fprompt = "card", 1, ""
        self.study, self.brief, self.ready = False, {}, set()
        self.recset = set()
        self.seq = 0  # 문제가 바뀔 때마다 1씩 늘어요(클라이언트가 새 문제인지 알아보는 용도)
        self.loop, self.stopv = False, {}  # 무한 루프 모드: 문제별로 '그만풀기'를 체크한 사람들
        self.sig = None

    def arm(self):
        """문제가 시작될 때마다 타이머를 새로 건다. 끄면 취소만 한다."""
        if self.task:
            self.task.cancel()
            self.task = None
        if self.phase == "exam" and self.timer_on:
            self.deadline = time.time() + self.timer_secs
            self.task = asyncio.create_task(expire(self, self.qi, self.sid))

    def revealed(self):
        return self.phase == "exam" and bool(self.players) and all(p.done for p in self.players.values())

    def reset_answers(self):
        self.logged = False
        self.seq += 1
        for p in self.players.values():
            p.done, p.text, p.draft = False, "", ""


BRIEF = {"table": {}, "users": {}}


def load_briefing():
    """briefing.json(최근 기록의 오답 + 교육과정표)을 읽는다. 이 파일은 기록 파일을 받아서 make_briefing.py 로 만들어요."""
    global BRIEF
    f = HERE / "briefing.json"
    try:
        BRIEF = json.loads(f.read_text("utf-8")) if f.exists() else BRIEF
        print(f"브리핑 파일: 사용자 {len(BRIEF.get('users', {}))}명")
    except (OSError, ValueError):
        print("briefing.json 을 읽지 못했어요.")


def _nz(t):
    return re.sub(r"[\s·,，]+", "", str(t)).lower()


def brief_for(username):
    """'정기 스터디' 영상 자료. 가장 최근 시험의 오답이 중심이고, 누적 기록(연속·반복·만성 오답)을 덧붙인다."""
    u = BRIEF.get("users", {}).get(str(username).lower())
    ss = sorted((u or {}).get("sessions", []), key=lambda s: s.get("started", ""))
    if not ss or not ss[-1].get("wrong"):
        return None
    last = ss[-1]
    hist = {}  # (과목,문제) -> 시험별 결과(오래된 순): None=안 나옴, 문자열=틀린 답, ""=맞힘
    for k, s in enumerate(ss):
        for w in s.get("wrong", []):
            hist.setdefault((w["subject"], w["question"]), [None] * len(ss))[k] = w.get("answer", "") or "(못 씀)"
        for sb, q in s.get("ok", []):
            hist.setdefault((sb, q), [None] * len(ss))[k] = ""
    def stat(key):
        h = hist[key]
        wr = [a for a in h if a]
        streak = 0
        for a in reversed(h):
            if a:
                streak += 1
            else:
                break
        last_a = h[-1] or ""
        same = sum(1 for a in h[:-1] if a and last_a and _nz(a) == _nz(last_a))
        return {"times": len(wr), "asked": sum(1 for a in h if a is not None), "streak": streak, "same": same,
                "prev": [a for a in h[:-1] if a][-3:]}
    wrong = {(w["subject"], w["question"]): w for w in last["wrong"]}
    chronic = []  # 이번엔 맞혔(거나 안 나왔)지만 예전에 자꾸 틀린 것
    for key, h in hist.items():
        if key in wrong:
            continue
        st = stat(key)
        if st["times"] >= 2:
            chronic.append((st["times"], key, st))
    chronic.sort(key=lambda x: -x[0])
    chronic = chronic[:3]
    subs = []
    for key in list(wrong) + [c[1] for c in chronic]:
        if key[0] not in subs:
            subs.append(key[0])
    cells, seen = [], set()
    for sb in subs:
        for q, c in BRIEF.get("table", {}).get(sb, {}).items():
            seen.add((sb, q))
            w = wrong.get((sb, q))
            cell = {"subject": sb, "question": q, "correct": c, "answer": w["answer"] if w else "", "wrong": bool(w)}
            if (sb, q) in hist and (w or any(c2[1] == (sb, q) for c2 in chronic)):
                cell.update(stat((sb, q)))
            cells.append(cell)
    for key, w in wrong.items():  # 표에 없는 문제도 빠뜨리지 않는다
        if key not in seen:
            cells.append({"subject": key[0], "question": key[1], "correct": w.get("correct", ""), "answer": w["answer"],
                          "wrong": True, **stat(key)})
    for c in cells:
        if any(ch[1] == (c["subject"], c["question"]) for ch in chronic):
            c["chronic"] = True
    return {"nick": (u or {}).get("nick", ""), "date": last.get("date", ""), "started": last.get("started", ""),
            "total": last.get("total", len(last["wrong"])), "sessions": len(ss), "cells": cells}


def room_begin(room):
    """시험 시작: '정기 스터디'면 먼저 꾸지람 영상을 한 번 보여 주고, 모두가 다 볼 때까지 기다렸다가 같이 시작한다."""
    room.brief, room.ready = {}, set()
    if room.study:
        for p in room.players.values():
            u = user_row(p.uid)
            b = brief_for(u["username"]) if u else None
            if b:
                room.brief[p.id] = b
            else:
                room.ready.add(p.id)  # 틀린 기록이 없는 사람은 볼 게 없으니 바로 '다 봤음'
    if room.study and not all(x in room.ready for x in room.players):
        room.phase = "scold"
        if room.task:
            room.task.cancel()
            room.task = None
    else:
        room.phase = "exam"
        room.arm()


rooms = {}
watchers = {}  # 로그인했지만 아직 방에 안 들어간 접속들 (방 목록을 실시간으로 보내 준다)


def room_list():
    out = []
    for r in rooms.values():
        if not r.players:
            continue
        hp = r.players.get(r.host) or next(iter(r.players.values()))
        out.append({"code": r.code, "host": hp.nick, "char": hp.char, "n": len(r.players), "max": MAX_PLAYERS,
                    "phase": r.phase, "mode": r.mode, "level": r.level, "names": [q.nick for q in r.players.values()]})
    out.sort(key=lambda x: (x["phase"] != "lobby", x["code"]))
    return out


async def push_rooms(only=None):
    txt = json.dumps({"t": "rooms", "list": room_list()}, ensure_ascii=False)
    for w in ([only] if only else list(watchers.values())):
        try:
            await ws_send(w, txt)
        except Exception:
            watchers.pop(id(w), None)


def new_code():
    while True:
        c = "".join(secrets.choice("ABCDEFGHJKMNPQRSTUVWXYZ23456789") for _ in range(4))
        if c not in rooms:
            return c


async def expire(room, qi, sid):
    """시간이 다 되면 아직 입력완료를 안 누른 사람도, 쓰던 내용 그대로 제출 처리하고 정답을 공개한다."""
    try:
        await asyncio.sleep(room.timer_secs)
    except asyncio.CancelledError:
        return
    if room.phase == "exam" and room.qi == qi and room.sid == sid and not room.revealed():
        for p in room.players.values():
            if not p.done:
                p.done, p.text = True, (clean_html(p.draft) if room.deck[room.qi].get("free") else p.draft)
        await broadcast(room)


async def send_all(room, obj):
    txt = json.dumps(obj, ensure_ascii=False)
    for p in list(room.players.values()):
        try:
            await ws_send(p.w, txt)
        except Exception:
            pass


def view(room, me):
    """사람마다 따로 만들어 보냄: 공개 전에는 다른 사람의 답안을 아예 보내지 않는다."""
    cards = load_cards()
    d = {"t": "state", "me": me.id, "code": room.code, "phase": room.phase, "host": room.host,
         "players": [{"id": p.id, "nick": p.nick, "char": p.char, "done": p.done, "rec": p.rec} for p in room.players.values()],
         "subjects": [s for s, c in cards.items() if c], "counts": {s: len(c) for s, c in cards.items() if c}}
    d["timer"] = {"on": room.timer_on, "secs": room.timer_secs}
    d["fprompt"] = room.fprompt
    d["loop"] = room.loop
    d["seq"] = room.seq
    ur_ = user_row(me.uid)
    d["admin"] = bool(ur_ and ur_["admin"])
    d["mode"], d["level"], d["msubjects"] = room.mode, room.level, {s: len(v) for s, v in MODELS.items()}
    if room.phase == "lobby":
        d["mlist"] = {s: [x["name"] for x in v] for s, v in MODELS.items()}
    if room.phase == "scold":
        d["brief"] = getattr(room, "brief", {}).get(me.id)
        d["ready"] = list(getattr(room, "ready", ()))
        d["briefid"] = room.sid
    if room.phase == "exam":
        if room.timer_on and not room.revealed():
            d["left"] = max(0.0, room.deadline - time.time())
        cur = room.deck[room.qi]
        d.update(qi=room.qi, total=len(room.deck), question=cur.get("pub", cur))
        if room.loop:
            vs = room.stopv.get((cur["subject"], cur["text"]), set())
            d["stop"] = {"me": me.id in vs, "n": sum(1 for x in room.players if x in vs), "all": len(room.players)}
        if room.revealed():
            d["answers"] = {p.id: p.text for p in room.players.values()}
            q = room.deck[room.qi]  # 지금 문제에 대한 내 기록(풀면서 틀린 문제 체크용)
            r = db.execute(
                "SELECT a.rowid,(SELECT 1 FROM favorites f WHERE f.user_id=a.user_id AND f.subject=a.subject "
                "AND f.question=a.question) FROM answers a WHERE a.sid=? AND a.user_id=? AND a.subject=? "
                "AND a.question=? ORDER BY a.rowid DESC LIMIT 1", (room.sid, me.uid, q["subject"], q["text"])).fetchone()
            d["my"] = {"id": r[0], "fav": bool(r[1])} if r else None
            c = db.execute("SELECT answer FROM cards WHERE subject=? AND text=? LIMIT 1", (q["subject"], q["text"])).fetchone()
            d["correct"] = (c[0] if c else "") or ""
            if q.get("model"):
                d["correct"] = correct_text(q)
                d["model"] = {"level": q["level"], "steps": q["model"]["steps"]}
                if q["level"] in (2, 3):
                    d["model"]["blanks"] = [x for x, _ in q["blanks"]]
            elif not q.get("free"):
                d["cgrades"] = {p.id: card_grade(d["correct"], p.text) for p in room.players.values()}
    if room.phase == "end":
        ur = user_row(me.uid)
        d["record"] = {"on": me.uid in room.recset, "user": ur["username"] if ur else "", "sid": room.sid, "room": room.code,
                      "admin": bool(ur and ur["admin"])}
    if room.phase == "end":  # 내 채점표: 이번 시험에서 내가 쓴 답 + 현재 즐겨찾기 여부
        d["review"] = [{"id": i, "subject": sb, "question": q, "answer": an, "fav": bool(fv), "correct": co or ""} for i, sb, q, an, fv, co in db.execute(
            "SELECT a.rowid,a.subject,a.question,a.answer,(SELECT 1 FROM favorites f WHERE f.user_id=a.user_id "
            "AND f.subject=a.subject AND f.question=a.question), "
            "COALESCE(NULLIF(a.correct,''),(SELECT c.answer FROM cards c WHERE c.subject=a.subject AND c.text=a.question LIMIT 1)) "
            "FROM answers a WHERE a.sid=? AND a.user_id=? "
            "ORDER BY a.rowid", (room.sid, me.uid))]
    return d


async def ws_send(w, text):
    b = text.encode()
    n = len(b)
    head = bytes([0x81, n]) if n < 126 else bytes([0x81, 126]) + struct.pack(">H", n) if n < 65536 \
        else bytes([0x81, 127]) + struct.pack(">Q", n)
    w.write(head + b)
    await w.drain()


async def ws_recv(r, w):
    while True:
        b0, b1 = await r.readexactly(2)
        op, n = b0 & 15, b1 & 127
        if n == 126:
            n = struct.unpack(">H", await r.readexactly(2))[0]
        elif n == 127:
            n = struct.unpack(">Q", await r.readexactly(8))[0]
        if n > 600000:
            return None
        mask = await r.readexactly(4)
        data = bytes(c ^ mask[i % 4] for i, c in enumerate(await r.readexactly(n)))
        if op == 8:
            return None
        if op == 9:  # ping -> pong
            w.write(bytes([0x8A, len(data)]) + data)
        elif op == 1:
            return data.decode()


async def broadcast(room):
    if room.revealed() and not room.logged:
        room.logged = True
        q = room.deck[room.qi]
        if not q.get("free"):  # 자유 모드 종이는 서버에 저장하지 않는다 (각자 내려받기)
            mdl = bool(q.get("model"))
            db.executemany("INSERT INTO answers(ts,room,nick,subject,question,answer,user_id,sid,correct) VALUES(?,?,?,?,?,?,?,?,?)",
                           [(time.time(), room.code, p.nick, q["subject"], q["text"], readable(q, p.text) if mdl else p.text,
                             p.uid, room.sid, correct_text(q) if mdl else None) for p in room.players.values()])
            db.commit()
    for p in list(room.players.values()):
        try:
            await ws_send(p.w, json.dumps(view(room, p), ensure_ascii=False))
        except Exception:
            pass
    sig = (room.phase, len(room.players), room.host, room.mode, room.level)
    if sig != room.sig:  # 방 목록에 보이는 내용이 바뀌었을 때만 목록을 새로 보낸다
        room.sig = sig
        await push_rooms()


async def join(m, w, user):
    code = new_code() if m.get("new") else str(m.get("room", "")).strip()[:12]
    char = m.get("char") if m.get("char") in CHARS else (user["char"] if user["char"] in CHARS else CHARS[0])
    room, err = rooms.get(code), None
    if not room and not m.get("new"):
        err = "방이 사라졌어요. 목록에서 다시 골라 주세요."
    elif room and room.phase != "lobby":
        err = "이미 시험이 시작된 방이에요."
    elif room and len(room.players) >= MAX_PLAYERS:
        err = "방이 가득 찼어요. (최대 4명)"
    elif room and any(q.uid == user["id"] for q in room.players.values()):
        err = "이미 이 방에 접속 중이에요."
    if err:
        await ws_send(w, err_msg(err))
        return None, None
    if char != user["char"]:
        user["char"] = char
        db.execute("UPDATE users SET char=? WHERE id=?", (char, user["id"]))
        db.commit()
    room = rooms.setdefault(code, Room(code))
    p = Player(os.urandom(4).hex(), user["nick"], char, w, user["id"])
    room.players[p.id] = p
    if room.host is None:
        room.host = p.id
    await broadcast(room)
    await ws_send(w, json.dumps({"t": "chathist", "list": room.chat}, ensure_ascii=False))
    return p, room


REACTS = 7


async def act(room, p, t, m):
    host = room.host == p.id
    if t == "draft":  # 쓰는 중인 내용 (타이머가 끝났을 때 그대로 제출하기 위해)
        fr = room.phase == "exam" and room.deck[room.qi].get("free")
        p.draft = str(m.get("text", ""))[:400000 if fr else 4000]
        return
    if t == "chat":
        text = str(m.get("text", "")).strip()[:200]
        now = time.time()
        if text and now - p.last_msg > 0.4:
            p.last_msg = now
            msg = {"t": "chat", "nick": p.nick, "char": p.char, "text": text, "ts": now}
            room.chat = (room.chat + [msg])[-60:]
            await send_all(room, msg)
        return
    if t == "react":
        k, now = m.get("k"), time.time()
        if isinstance(k, int) and 0 <= k < REACTS and now - p.last_msg > 0.25:
            p.last_msg = now
            await send_all(room, {"t": "react", "nick": p.nick, "k": k})
        return
    if t == "rec_all" and room.phase == "end":  # 관리자만: 이번 시험을 친 모든 사람의 기록 파일 내용
        ur = user_row(p.uid)
        if ur and ur["admin"]:
            files = []
            for (uid,) in db.execute("SELECT DISTINCT user_id FROM answers WHERE sid=?", (room.sid,)).fetchall():
                u = user_row(uid)
                if not u:
                    continue
                items = [{"subject": sb, "question": q, "answer": an or "", "correct": co or "", "wrong": bool(wr)}
                         for sb, q, an, wr, co in db.execute(
                             "SELECT a.subject,a.question,a.answer,a.wrong,COALESCE(NULLIF(a.correct,''),(SELECT c.answer FROM cards c WHERE c.subject=a.subject "
                             "AND c.text=a.question LIMIT 1)) FROM answers a WHERE a.sid=? AND a.user_id=? ORDER BY a.rowid",
                             (room.sid, uid))]
                files.append({"user": u["username"], "nick": u["nick"], "sid": room.sid, "room": room.code, "items": items})
            await ws_send(p.w, json.dumps({"t": "recall", "list": files}, ensure_ascii=False))
        return
    if t == "rec" and room.phase == "lobby":
        p.rec = bool(m.get("on"))
        await broadcast(room)
        return
    if t == "timer" and host and room.phase == "lobby":
        room.timer_on = bool(m.get("on"))
        try:
            room.timer_secs = max(5, min(3600, int(m.get("secs", 60))))
        except (TypeError, ValueError):
            pass
        await broadcast(room)
        return
    if t == "mode" and host and room.phase == "lobby":
        room.mode = m.get("mode") if m.get("mode") in ("model", "free") else "card"
        if "prompt" in m:
            room.fprompt = str(m.get("prompt", ""))[:300]
        try:
            room.level = max(1, min(LEVELS, int(m.get("level", room.level))))
        except (TypeError, ValueError):
            pass
        await broadcast(room)
        return
    if t == "start" and host and room.phase == "lobby" and m.get("mode") == "free":
        room.mode, room.fprompt = "free", str(m.get("prompt", room.fprompt))[:300]
        room.timer_on = bool(m.get("timer_on"))
        try:
            room.timer_secs = max(5, min(3600, int(m.get("timer_secs", room.timer_secs))))
        except (TypeError, ValueError):
            pass
        ttl = room.fprompt.strip() or "백지에 자유롭게 적어 보세요"
        room.deck = [{"subject": "자유 모드", "text": ttl, "free": True, "pub": {"kind": "free", "subject": "자유 모드", "text": ttl}}]
        room.qi, room.phase, room.sid = 0, "exam", str(time.time())
        room.study = False
        room.loop, room.stopv = False, {}
        room.recset = set()
        room.reset_answers()
        room.arm()
    elif t == "start" and host and room.phase == "lobby" and m.get("mode") == "model":
        names = [x for x in m.get("subjects", []) if x in MODELS] if isinstance(m.get("subjects"), list) else list(MODELS)
        try:
            lv = max(1, min(LEVELS, int(m.get("level", 1))))
        except (TypeError, ValueError):
            lv = 1
        pool = [(sb, md) for sb in names for md in MODELS[sb]]
        if isinstance(m.get("models"), list):  # 방장이 고른 모형만 (이미 외운 모형은 뺄 수 있음)
            ok = {x for x in m["models"] if isinstance(x, str)}
            pool = [(sb, md) for sb, md in pool if sb + "|" + md["name"] in ok]
        if m.get("fav"):
            uids = [q.uid for q in room.players.values()]
            keys = {(sb, c) for sb, c in db.execute(
                "SELECT DISTINCT subject,question FROM favorites WHERE question LIKE '[모형] %%' AND user_id IN (%s)"
                % ",".join("?" * len(uids)), uids)}
            pool = [(sb, md) for sb, md in pool if (sb, "[모형] " + md["name"]) in keys]
        if not pool:
            await ws_send(p.w, err_msg("틀린 모형으로 체크된 문제가 없어요." if m.get("fav") else "고른 모형이 없어요. 시험 볼 모형을 하나 이상 켜 주세요."))
            return
        random.shuffle(pool)
        room.mode, room.level = "model", lv
        room.timer_on = bool(m.get("timer_on"))
        try:
            room.timer_secs = max(5, min(3600, int(m.get("timer_secs", room.timer_secs))))
        except (TypeError, ValueError):
            pass
        room.deck, room.qi, room.phase, room.sid = [model_item(sb, md, lv) for sb, md in pool], 0, "exam", str(time.time())
        room.recset = {q.uid for q in room.players.values() if q.rec}
        room.reset_answers()
        room.study = bool(m.get("study")) and bool((user_row(p.uid) or {}).get("admin"))
        room.loop, room.stopv = bool(m.get("loop")), {}
        room_begin(room)
    elif t == "start" and host and room.phase == "lobby":
        room.mode = "card"
        cards = load_cards()
        names = [x for x in m["subjects"] if x in cards] if isinstance(m.get("subjects"), list) else list(cards)
        if m.get("fav"):  # 오답 시험: 방에 있는 사람들이 체크한 문제의 합집합
            uids = [q.uid for q in room.players.values()]
            rows = db.execute("SELECT DISTINCT subject,question FROM favorites WHERE user_id IN (%s)"
                              % ",".join("?" * len(uids)), uids).fetchall()
            deck = [{"subject": sb, "text": c} for sb, c in rows if sb in names and c in cards.get(sb, [])]
        else:
            deck = [{"subject": sb, "text": c} for sb in names for c in cards[sb]]
        if not deck:
            await ws_send(p.w, err_msg("틀린 문제로 체크된 문제가 없어요." if m.get("fav") else "문제가 없어요."))
            return
        random.shuffle(deck)
        room.timer_on = bool(m.get("timer_on"))
        try:
            room.timer_secs = max(5, min(3600, int(m.get("timer_secs", room.timer_secs))))
        except (TypeError, ValueError):
            pass
        room.deck, room.qi, room.phase, room.sid = deck, 0, "exam", str(time.time())
        room.recset = {q.uid for q in room.players.values() if q.rec}
        room.reset_answers()
        room.study = bool(m.get("study")) and bool((user_row(p.uid) or {}).get("admin"))
        room.loop, room.stopv = bool(m.get("loop")), {}
        room_begin(room)
    elif t == "ready" and room.phase == "scold":
        room.ready.add(p.id)
        if all(x in room.ready for x in room.players):
            room.phase = "exam"
            room.arm()
    elif t == "skip" and host and room.phase == "scold":
        room.phase = "exam"
        room.arm()
    elif t == "done" and room.phase == "exam" and not room.revealed():
        p.done = bool(m.get("on"))
        cq = room.deck[room.qi]
        p.text = (clean_html(m.get("text", "")) if cq.get("free") else
                  str(m.get("text", ""))[:4000 if cq.get("model") else 500]) if p.done else ""
    elif t == "stop" and room.loop and room.revealed():  # 무한 루프: 이 문제 '그만풀기' 체크/해제
        cq = room.deck[room.qi]
        vs = room.stopv.setdefault((cq["subject"], cq["text"]), set())
        vs.add(p.id) if m.get("on") else vs.discard(p.id)
    elif t == "next" and host and room.revealed():
        if room.loop:
            cq = room.deck[room.qi]
            vs = room.stopv.get((cq["subject"], cq["text"]), set())
            if all(x in vs for x in room.players):  # 모두가 그만풀기 → 이 문제는 덱에서 뺀다
                room.deck.pop(room.qi)
            else:
                room.qi += 1
            if room.deck and room.qi >= len(room.deck):
                room.qi = 0
                random.shuffle(room.deck)  # 한 바퀴 돌았으면 다시 섞어서 반복
            if not room.deck:
                room.phase = "end"
        else:
            room.qi += 1
            if room.qi >= len(room.deck):
                room.phase = "end"
        room.reset_answers()
        room.arm()
    elif t == "mark" and (room.phase == "end" or room.revealed()):
        row = db.execute("SELECT subject,question FROM answers WHERE rowid=? AND user_id=? AND sid=?",
                         (m.get("id"), p.uid, room.sid)).fetchone()
        if row:
            wrong = bool(m.get("wrong"))
            db.execute("UPDATE answers SET wrong=? WHERE rowid=?", (int(wrong), m.get("id")))
            if wrong:
                db.execute("INSERT OR IGNORE INTO favorites VALUES(?,?,?)", (p.uid, *row))
            else:
                db.execute("DELETE FROM favorites WHERE user_id=? AND subject=? AND question=?", (p.uid, *row))
            db.commit()
        return
    elif t == "back" and host and room.phase == "end":
        room.phase = "lobby"
        room.arm()
    else:
        return
    await broadcast(room)


async def leave(room, p):
    room.players.pop(p.id, None)
    if not room.players:
        if room.task:
            room.task.cancel()
        rooms.pop(room.code, None)
        await push_rooms()
        return
    if room.host == p.id:
        room.host = next(iter(room.players))
    if room.phase == "scold" and all(x in room.ready for x in room.players):
        room.phase = "exam"
        room.arm()
    await broadcast(room)


async def login(m, w):
    u, t = None, m.get("t")
    if t == "login":
        row = db.execute("SELECT id,pw FROM users WHERE username=?",
                         (str(m.get("username", "")).strip().lower(),)).fetchone()
        if row and await asyncio.to_thread(check_pw, str(m.get("password", "")), row[1]):
            u = user_row(row[0])
            u["token"] = secrets.token_urlsafe(32)
            db.execute("INSERT INTO sessions VALUES(?,?,?)", (sha(u["token"]), u["id"], time.time()))
            db.commit()
        msg = "아이디 또는 비밀번호가 틀렸어요."
    elif t == "resume":
        tok = str(m.get("token", ""))
        row = db.execute("SELECT uid FROM sessions WHERE token=? AND ts>?",
                         (sha(tok), time.time() - SESSION_SEC)).fetchone()
        u = user_row(row[0]) if row else None
        if u:
            u["token"] = tok
        msg = "다시 로그인해 주세요."
    else:
        return None
    await ws_send(w, authed(u) if u else err_msg(msg))
    return u


async def admin(m, w, user):
    t, msg = m["t"], None
    if t == "admin_add":
        un = str(m.get("username", "")).strip().lower()
        pw, nick = str(m.get("password", "")), str(m.get("nick", "")).strip()[:12]
        if not (3 <= len(un) <= 20 and un.isascii() and un.isalnum()):
            msg = "아이디는 영문/숫자 3~20자로 입력하세요."
        elif len(pw) < 6:
            msg = "비밀번호는 6자 이상이어야 해요."
        elif not nick:
            msg = "닉네임을 입력하세요."
        else:
            try:
                h = await asyncio.to_thread(hash_pw, pw)
                if db.execute("SELECT 1 FROM users WHERE username=?", (un,)).fetchone():  # 이미 있으면 비밀번호/닉네임 변경
                    db.execute("UPDATE users SET pw=?,nick=? WHERE username=?", (h, nick, un))
                else:
                    db.execute("INSERT INTO users(username,pw,nick,char) VALUES(?,?,?,?)", (un, h, nick, CHARS[0]))
                db.commit()
                save_users_file()
            except sqlite3.IntegrityError:
                msg = "이미 있는 아이디 또는 닉네임이에요."
    elif t == "admin_del" and m.get("id") != user["id"]:
        db.execute("DELETE FROM users WHERE id=?", (m.get("id"),))
        db.execute("DELETE FROM sessions WHERE uid=?", (m.get("id"),))
        db.commit()
        save_users_file()
    if msg:
        await ws_send(w, err_msg(msg))
    rows = db.execute("SELECT id,username,nick,admin FROM users ORDER BY id").fetchall()
    await ws_send(w, json.dumps({"t": "users", "list": [
        {"id": i, "username": un, "nick": n, "admin": bool(ad)} for i, un, n, ad in rows]}, ensure_ascii=False))


async def history(w, user, uid):
    if uid != user["id"] and not user["admin"]:
        return
    u = user_row(uid)
    if not u:
        return
    total, graded, wrong = db.execute(
        "SELECT COUNT(*),COUNT(wrong),COALESCE(SUM(wrong),0) FROM answers WHERE user_id=?", (uid,)).fetchone()
    subjects = [{"subject": sb, "n": n, "wrong": wr} for sb, n, wr in db.execute(
        "SELECT subject,COUNT(*),COALESCE(SUM(wrong),0) FROM answers WHERE user_id=? GROUP BY subject", (uid,))]
    recent = [{"ts": ts, "subject": sb, "question": q, "answer": an, "wrong": wr == 1} for ts, sb, q, an, wr in db.execute(
        "SELECT ts,subject,question,answer,wrong FROM answers WHERE user_id=? ORDER BY rowid DESC LIMIT 40", (uid,))]
    favs = db.execute("SELECT COUNT(*) FROM favorites WHERE user_id=?", (uid,)).fetchone()[0]
    sess = {}
    for fn, st, dt, sb, q, an, co, wr in db.execute(
            "SELECT file,started,date,subject,question,answer,correct,wrong FROM past WHERE uid=? ORDER BY started DESC,file,idx", (uid,)):
        e = sess.setdefault(fn, {"file": fn, "started": st, "date": dt, "n": 0, "wrong": 0, "items": []})
        e["n"] += 1
        e["wrong"] += wr
        e["items"].append({"subject": sb, "question": q, "answer": an, "correct": co, "wrong": bool(wr)})
    wrongs = [{"subject": sb, "question": q, "times": tm, "correct": co or ""} for sb, q, tm, co in db.execute(
        "SELECT f.subject,f.question,(SELECT COUNT(*) FROM past p WHERE p.uid=f.user_id AND p.subject=f.subject "
        "AND p.question=f.question AND p.wrong=1),(SELECT c.answer FROM cards c WHERE c.subject=f.subject AND c.text=f.question LIMIT 1) "
        "FROM favorites f WHERE f.user_id=? ORDER BY f.subject LIMIT 400", (uid,))]
    await ws_send(w, json.dumps({"t": "history", "nick": u["nick"], "total": total, "graded": graded,
                                 "wrong": wrong, "favs": favs, "subjects": subjects, "recent": recent,
                                 "past": list(sess.values()), "wrongs": wrongs},
                                ensure_ascii=False))


async def send_cards(w):
    rows = db.execute("SELECT id,subject,text,answer FROM cards ORDER BY id").fetchall()
    lst = [{"name": n, "cards": [{"id": i, "text": t, "answer": an or ""} for i, sb, t, an in rows if sb == n]}
           for (n,) in db.execute("SELECT name FROM subjects ORDER BY rowid")]
    await ws_send(w, json.dumps({"t": "cards", "list": lst, "local": not os.environ.get("RENDER")}, ensure_ascii=False))


async def cards_admin(m, w):
    t, msg = m["t"], None
    name, text = str(m.get("subject", "")).strip()[:20], str(m.get("text", "")).strip()[:200]
    answer = str(m.get("answer", "")).strip()[:500]
    if t == "cards_add_subject":
        if name:
            db.execute("INSERT OR IGNORE INTO subjects VALUES(?)", (name,))
        else:
            msg = "과목 이름을 입력하세요."
    elif t == "cards_del_subject":
        db.execute("DELETE FROM cards WHERE subject=?", (name,))
        db.execute("DELETE FROM subjects WHERE name=?", (name,))
    elif t == "cards_add":
        if text:
            db.execute("INSERT INTO cards(subject,text,answer) SELECT name,?,? FROM subjects WHERE name=?", (text, answer, name))
        else:
            msg = "문제 내용을 입력하세요."
    elif t == "cards_del":
        db.execute("DELETE FROM cards WHERE id=?", (m.get("id"),))
    elif t == "cards_edit":
        if text:
            db.execute("UPDATE cards SET text=?,answer=? WHERE id=?", (text, answer, m.get("id")))
        else:
            msg = "문제 내용은 비울 수 없어요."
    db.commit()
    save_cards_file()
    if t == "cards_edit" and not msg:  # 고친 칸은 화면에 이미 반영돼 있어서 다시 그리지 않는다
        return
    if msg:
        await ws_send(w, err_msg(msg))
    await send_cards(w)


async def handle(r, w):
    p = room = None
    try:
        head = await r.readuntil(b"\r\n\r\n")
        lines = head.decode().split("\r\n")
        path = lines[0].split()[1]
        h = {k.lower(): v for k, v in (l.split(": ", 1) for l in lines[1:] if ": " in l)}
        if h.get("upgrade", "").lower() != "websocket":
            if path.split("?")[0] == "/":
                body = (HERE / "index.html").read_bytes()
                w.write(b"HTTP/1.1 200 OK\r\nContent-Type: text/html; charset=utf-8\r\n"
                        b"Content-Length: %d\r\nConnection: close\r\n\r\n" % len(body) + body)
            elif path.startswith("/study_img/"):
                await study_img(w, path)
            else:
                w.write(b"HTTP/1.1 404 Not Found\r\nContent-Length: 0\r\nConnection: close\r\n\r\n")
            await w.drain()
            return
        key = base64.b64encode(hashlib.sha1(h["sec-websocket-key"].encode() + GUID).digest())
        w.write(b"HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\n"
                b"Sec-WebSocket-Accept: " + key + b"\r\n\r\n")
        await w.drain()
        user, fails = None, 0
        while (msg := await ws_recv(r, w)) is not None:
            m = json.loads(msg)
            t = str(m.get("t"))
            if user is None:
                user = await login(m, w)
                if user:
                    watchers[id(w)] = w
                    await push_rooms(w)
                if user is None:
                    fails += 1
                    await asyncio.sleep(1)
                    if fails >= 5:
                        break
            elif p is None:
                if t == "join":
                    p, room = await join(m, w, user)
                    if p:
                        watchers.pop(id(w), None)
                elif t == "history":
                    await history(w, user, int(m.get("uid") or user["id"]))
                elif t == "study_get" and user["username"] == STUDY_USER:
                    await ws_send(w, json.dumps({"t": "study", "data": load_study()}, ensure_ascii=False))
                elif t == "cards_get" and user["admin"]:
                    await send_cards(w)
                elif t.startswith("cards_") and user["admin"]:
                    await cards_admin(m, w)
                elif t.startswith("admin_") and user["admin"]:
                    await admin(m, w, user)
            elif t == "leave":
                await leave(room, p)
                p = room = None
                watchers[id(w)] = w
                await ws_send(w, authed(user))
                await push_rooms(w)
            else:
                await act(room, p, t, m)
    except (asyncio.IncompleteReadError, ConnectionError, json.JSONDecodeError, KeyError, IndexError, ValueError, TypeError):
        pass
    finally:
        watchers.pop(id(w), None)
        if p:
            await leave(room, p)
        w.close()


async def main():
    load_users()
    if not db.execute("SELECT 1 FROM users").fetchone():
        pw = os.environ.get("ADMIN_PASSWORD") or secrets.token_urlsafe(8)
        db.execute("INSERT INTO users(username,pw,nick,char,admin) VALUES('admin',?,'선생님',?,1)",
                   (hash_pw(pw), CHARS[0]))
        db.commit()
        print(f"관리자 계정을 만들었어요. 아이디: admin / 비밀번호: {pw}")
    sync_cards()
    load_records()
    load_briefing()
    load_models()
    port = int(os.environ.get("PORT", 8000))
    server = await asyncio.start_server(handle, "0.0.0.0", port)
    print(f"서버 시작: http://localhost:{port}")
    async with server:
        await server.serve_forever()


if __name__ == "__main__":
    asyncio.run(main())
