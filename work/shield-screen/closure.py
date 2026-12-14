"""Fetch the transitive import closure of given Lean files into the local cache; write a path map."""
import sys, re, json, time
sys.path.insert(0, '.')
from principia import leanfiles as lf
files = lf.load_index()
roots = sys.argv[1:]
seen = {}
todo = list(roots)
while todo:
    p = todo.pop()
    if p in seen: continue
    try:
        f = lf.resolve(p, files)
    except SystemExit:
        seen[p] = None; continue
    if f is None:
        seen[p] = None; continue
    lp = lf.local_path(f)
    import os
    if not os.path.exists(lp):
        lf.fetch(f); time.sleep(0.15)
    seen[p] = str(lp)
    txt = open(lp).read()
    for m in re.finditer(r'^import\s+(\S+)', txt, re.M):
        q = m.group(1).replace('.', '/') + '.lean'
        if q.startswith('Collatz/') and q not in seen:
            todo.append(q)
json.dump(seen, open('work/shield-screen/closure_paths.json', 'w'), indent=0)
print(len(seen), sum(1 for v in seen.values() if v))
