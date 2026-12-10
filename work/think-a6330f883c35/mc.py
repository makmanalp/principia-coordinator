# Sanity check of the measure formula behind Theorem A on a scaled-down instance:
# for random integers z, count backward words U I^E valid on z with coef(U) <= C; mean should be F(C)/3^E.
# python3 mc.py   (imports bounds.py from this folder)
import random, sys
from bounds import F
sys.setrecursionlimit(100000)
rng = random.Random(1)
CAP = 2**10   # prefixes may exceed C (only the final coefficient is bounded); cap the excursion
def count(z, C, E):
    # iterative DFS over words U (num/den = coef), then test I^E
    n = 0; st = [(z, 1.0)]
    while st:
        v, c = st.pop()
        # test tower I^E from v
        w = v; ok = True
        for _ in range(E):
            if w % 3 != 2: ok = False; break
            w = (2*w-1)//3
        n += ok and c <= C
        if 2*c <= C*CAP: st.append((2*v, 2*c))
        if v % 3 == 2: st.append(((2*v-1)//3, c*2/3))
    return n
for (C, E) in ((30.0, 3), (100.0, 5)):
    tot = 0; N = 300
    for _ in range(N):
        z = rng.getrandbits(400)
        tot += count(z, C, E)
    print("C=%g E=%d: mean count %.3f over %d z ; predicted F(C)/3^E = %.3f" % (C, E, tot/N, N, F(C, 800)/3**E))
