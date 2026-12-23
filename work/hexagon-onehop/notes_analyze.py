import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent))
from analyze import meta, rows, seen  # noqa: E402

ids = [l.split("\t")[0] for l in Path("work/hexagon-onehop/notes.tsv").read_text().splitlines()]
for rid in ids:
    m = meta(rid)
    d = rows(rid)
    date, auth = (m[0], m[1]) if m else ("?", "?")
    print(f"== {rid} {date} {auth} {(m[2] if m else '')[:90]}")
    lit = [h for h in d["hits"] if float(h["score"]) >= 20 and not seen(h)]
    for h in lit[:3]:
        print(f"  L {h['score']} {h['title'][:100]} | {h['id'][:50]}")
    nt = []
    for n in d["notes"][:15]:
        if n["id"] == rid:
            continue
        early = not n["date"] or date == "?" or n["date"][:16] < date[:16]
        if early and n["author"] and n["author"].lstrip("@") != auth.lstrip("@") and float(n["score"]) >= 7 and n["id"] not in ids:
            nt.append(n)
    for n in nt[:3]:
        print(f"  N {n['score']} {n['id']} {n['author']} {n['date'][:10]} {n['title'][:100]}")
