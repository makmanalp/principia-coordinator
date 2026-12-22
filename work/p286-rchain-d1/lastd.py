"""Does every reducible cycle-range word with some d>=2 step admit a reducing chain whose LAST step has d>=2?"""
import sys
from itertools import product
sys.path.insert(0, "<repo>/work/p286-rchain-d1")
from chains import chains, canon, primitive

Smax = int(sys.argv[1])
no, tot = [], 0
for S in range(2, Smax + 1):
    seen = set()
    for bits in product("01", repeat=S):
        w = "".join(bits); K = w.count("1")
        if not (0 < K < S and 3**K < 2**S): continue
        cw = canon(w)
        if cw in seen or not primitive(cw): continue
        seen.add(cw)
        ch = chains(cw, stop_first=False)
        ch = [c for c in ch if c]
        if not ch or all(all(st[3][1] == 1 for st in c) for c in ch): continue
        tot += 1
        if not any(c[-1][3][1] >= 2 for c in ch): no.append(cw)
print(f"S<={Smax}: reducible words with a d>=2 step: {tot}; with NO chain ending in d>=2: {len(no)}; first: {no[:5]}")
