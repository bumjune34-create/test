"""계정 추가/수정 도구: python make_users.py  (users.json 에 저장됩니다)
비밀번호는 암호화되어 저장돼요. 같은 아이디를 다시 입력하면 덮어씁니다."""
import getpass, hashlib, json, os
from pathlib import Path

F = Path(__file__).parent / "users.json"
users = json.loads(F.read_text("utf-8")) if F.exists() else []


def hash_pw(pw):
    salt = os.urandom(16)
    return salt.hex() + ":" + hashlib.pbkdf2_hmac("sha256", pw.encode(), salt, 200_000).hex()


while True:
    un = input("아이디 (그냥 Enter를 누르면 끝): ").strip().lower()
    if not un:
        break
    pw = getpass.getpass("비밀번호: ")
    nick = input("닉네임: ").strip()
    ch = input("캐릭터 이모지 (예: 🐶): ").strip() or "🐥"
    adm = input("관리자로 만들까요? (y/N): ").strip().lower() == "y"
    users = [u for u in users if u["username"] != un] + [
        {"username": un, "pw": hash_pw(pw), "nick": nick, "char": ch, "admin": adm}]
    F.write_text(json.dumps(users, ensure_ascii=False, indent=2), "utf-8")
    print("저장했어요.")
