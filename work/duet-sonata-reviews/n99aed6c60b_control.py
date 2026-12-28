# Control (Sonata): the same first-meeting date for random odd starts, by class mod 3, to see what is special to the OOE family.
import sys, math, random
sys.argv = [sys.argv[0], "0"]
src = open("n99aed6c60b_ooe.py").read().split("LIM = int(sys.argv[1])")[0]
exec(src)
rng = random.Random(7)
for name, pick in (("random odd m, 3 | m", lambda: 3*(2*rng.randrange(20000, 700000) + 1)), ("random odd m, m = 1 mod 3", lambda: 6*rng.randrange(20000, 350000) + 1), ("random odd m, m = 2 mod 3", lambda: 6*rng.randrange(20000, 350000) + 5)):
    n = 0; eq = 0; early = 0; ratios = []
    while n < 120:
        m = pick(); j, yb, orb = first_meeting(m); sig = next(i for i, v in enumerate(orb) if v < m)
        n += 1; eq += j == sig; early += j == 0; ratios.append(j/sig)
    print("%-26s: 120 starts ; j* = sigma: %d ; j* = 0 (a smaller start reaches m itself): %d ; mean j*/sigma: %.3f" % (name, eq, early, sum(ratios)/n))
