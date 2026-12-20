"""Row-free form.  O = set of odd times mod P.  Set-level condition for shifts (a,b), 1<=a,b<P:
    f(s) = [s+a in O] + [s-b in O] - [s in O]  is 0 or 1 for every s        (F)
Compare with the index-level hypotheses (M)+(G) of the odd row (any h, r; (S) not required here),
and check that under (F) the window counts are constant on matches.  Exact."""
from __future__ import annotations

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from descent import candidates, gaps_of, lyndon

PMAX = int(sys.argv[1])
agree = only_set = only_idx = 0
ex = []
for P in range(3, PMAX + 1):
    for w in lyndon(P):
        K = w.count("1")
        if K < 2 or K == P:
            continue
        g, off = gaps_of(w, "odd")
        idx = {(a, b) for h, a, r, b, gn in candidates(g, "odd", need_S=False)}
        O = [c == "1" for c in w]
        st = set()
        for a in range(1, P):
            for b in range(1, P):
                if all(0 <= O[(s + a) % P] + O[(s - b) % P] - O[s] <= 1 for s in range(P)):
                    st.add((a, b))
        agree += len(idx & st)
        only_set += len(st - idx)
        only_idx += len(idx - st)
        if (st - idx or idx - st) and len(ex) < 6:
            ex.append((w, sorted(st - idx)[:3], sorted(idx - st)[:3]))
print(f"P<={PMAX}, all primitive words with 2<=K<P (both signs of D): (a,b) pairs in both {agree}, "
      f"set-level only {only_set}, index-level only {only_idx}")
for e in ex:
    print("  ", e)
