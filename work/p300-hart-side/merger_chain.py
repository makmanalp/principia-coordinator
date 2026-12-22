"""Pandoro300: exact relative-state chain of two affine arms with a common Haar parameter
(Hart, square-root paper, Appendix A section 1), for T(x)=x/2 or (3x+s)/2.
State: Y = 3^m X + b with integer b, m >= 0. One fair letter a=X mod 2 per step; c=(a+b) mod 2.
Balanced meeting: m=0, b=0.  Start for the brief's pair (n, 3n+(3+s)/2): m=1, b=(3+s)/2.
Prints Pr(no meeting by l) and Pr(no grade tie by l), times sqrt(l). Evidence only."""
import math, random, sys

s = int(sys.argv[1]); N = int(sys.argv[2]); L = int(sys.argv[3])
m0, b0 = 1, (3 + s) // 2
ls = [2**j for j in range(2, 40) if 2**j <= L]
rnd = random.Random(12345 + s)
P3 = [3**i for i in range(L + 2)]
first_meet = []; first_tie = []
for _ in range(N):
    m, b = m0, b0
    tie = meet = None
    bits = rnd.getrandbits(L + 1)
    for t in range(1, L + 1):
        a = bits & 1; bits >>= 1
        c = (a + b) & 1
        mp = m + c - a
        if mp >= 0:
            b = ((3 * b if c else b) + s * c - (P3[mp] * s if a else 0)) // 2
            m = mp
        else:  # m=0, c=0, a=1: swap the roles
            # Y' = X'/3 + (b - s/3)/2  =>  X' = 3Y' - (3b - s)/2
            b = -(3 * b - s) // 2
            m = 1
        if m == 0 and tie is None:
            tie = t
        if m == 0 and b == 0:
            meet = t
            break
    first_meet.append(meet); first_tie.append(tie)
for l in ls:
    pm = sum(1 for x in first_meet if x is None or x > l) / N
    pt = sum(1 for x in first_tie if x is None or x > l) / N
    print("s=%d l=%6d P(no meet)=%.4f *sqrt(l)=%.3f   P(no tie)=%.4f *sqrt(l)=%.3f" % (s, l, pm, pm * math.sqrt(l), pt, pt * math.sqrt(l)), flush=True)
