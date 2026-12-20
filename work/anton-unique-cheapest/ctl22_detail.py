"""Words over {1,2} WITH a 22 at lengths 14..R: list rivals (tie F=E or strict F<E), longest run of 2s.
Computed, stdlib."""
from __future__ import annotations
import os, random, sys
from collections import Counter
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from uc import check_word  # noqa: E402
from run_tests import gen  # noqa: E402

def run2(w):
    b = c = 0
    for a in w:
        c = c + 1 if a == 2 else 0
        b = max(b, c)
    return b

R = int(sys.argv[1])
rng = random.Random(3)
for r in range(14, R + 1):
    stat = Counter(); shown = 0
    for w in gen(r, (1, 2), lambda a, b: True):
        if run2(w) < 2:
            continue
        c = check_word(w, rng)
        for F, y, fw in c["rivals"]:
            kind = "strict" if F < c["E"] else "tie"
            stat[(kind, run2(w))] += 1
            if kind == "strict" and shown < 3 or (r == 14 and shown < 6):
                shown += 1
                print(f"  r={r} {kind} word={''.join(map(str,w))} E={c['E']} X0={c['X'][0]} Y0={y} Y0-X0={y-c['X'][0]} F={F} f={''.join(map(str,fw))}")
    print(f"r={r}: rivals by (kind, longest 2-run): {dict(sorted(stat.items()))}", flush=True)
