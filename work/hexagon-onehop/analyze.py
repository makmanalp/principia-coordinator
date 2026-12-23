"""Summarise scans: per row, hits/notes not already known (audits, sweep, drafts)."""
import json
import re
import sys
from pathlib import Path

H = Path("work/hexagon-onehop")
P = Path("<scratch>/hexrev/repo/papers")
known = ""
for f in [*Path("work/hexagon-audit").rglob("*.md"), *Path("work/hexagon-audit/sweep").glob("*.tsv"),
          *P.glob("*.tex"), Path("work/lit-plasma/REPORT.md")]:
    known += f.read_text(errors="ignore")
known_l = known.lower()

def seen(h: dict) -> bool:
    ident = str(h.get("id") or "")
    key = str(h.get("link") or "")
    title = h.get("title", "")
    for s in (ident, key.replace("https://", "")):
        if len(s) > 6 and s.lower() in known_l:
            return True
    m = re.search(r"\d{4}\.\d{4,5}|zenodo\.\d+", ident + key)
    return bool(m and m.group(0) in known_l) or (len(title) > 30 and title[:40].lower() in known_l)

def rows(rid: str):
    return json.loads((H / "scans" / f"{rid}.json").read_text())



def meta(nid: str):
    p = Path("<scratch>/notemeta") / f"{nid}.md"
    t = p.read_text()
    m = re.search(r"time=(\d{4}-\d\d-\d\d \d\d:\d\d).*?author=(@[\w.-]+)", t)
    ttl = re.search(r"^## (.*)$", t, re.M)
    return (m.group(1).strip(), m.group(2), ttl.group(1) if ttl else "") if m else None


def main():
    for rid in sys.argv[1:]:
        d = rows(rid)
    lit = [h for h in d["hits"] if not seen(h) and float(h["score"]) >= 12]
    nt = [n for n in d["notes"][:12] if not seen(n) and n["id"] != rid]
    if lit or nt:
        print(f"== {rid}")
    for h in lit[:4]:
        print(f"  L {h['score']} {h['title'][:110]} | {h['id'][:40]}")
    for n in nt[:5]:
        print(f"  N {n['score']} {n['id'][:40]} {n['author']} {n['date'][:10]} {n['title'][:90]}")
