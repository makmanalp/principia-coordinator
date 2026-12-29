import sys
from collections import Counter
src = open("nd232be5e45_near.py").read().split("WIN = int(sys.argv[2])")[0]
exec(src)
# (a) wider window at the larger q; (b) control: the same window moved to Z + 1001 (a generic place at the same height)
for q, us in ((5, range(3, 60, 2)), (6, range(3, 46, 2)), (7, (1, 3, 5)), (8, (1,))):
    for name, off in (("at Z", 0), ("control, at Z + 1001", 1001)):
        cnt = Counter(); n = 0
        for u in us:
            m = 8**q * u - 5; Z = 9**q * u + off
            got = sorted(t - Z for t in reach(m, range(Z - 64, Z + 65))); n += 1; cnt.update(got)
        always = sorted(d for d, c in cnt.items() if c == n); some = sorted((d, c) for d, c in cnt.items() if c < n)
        print("q = %d, %d values of u, window |d| <= 64 %s: reached for every u: %s ; reached for some u: %d offsets, %d hits in all (mean %.2f per u) ; (9/8)^q = %.2f" % (
            q, n, name, always, len(some), sum(c for _, c in some), sum(c for _, c in some)/n, (9/8)**q), flush=True)
