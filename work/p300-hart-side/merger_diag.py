"""Pandoro300 diagnostic: for A=n, B=3n+2 (Collatz shortcut), fair 600-bit n,
P(d_i != 0 for all i<=l), P(no integer merger by l), and the relative offset
B - 3^{d} A at the dates d=0 for unmerged rows. Evidence only."""
import math, random, sys
c = int(sys.argv[1]) if len(sys.argv) > 1 else 1
T = lambda x: x >> 1 if x % 2 == 0 else (3 * x + c) // 2
rnd = random.Random(3)
N, L = 4000, 512
ls = [8, 32, 128, 512]
noz = {l: 0 for l in ls}; nom = {l: 0 for l in ls}
offs = []
for _ in range(N):
    n = rnd.getrandbits(600) | (1 << 599)
    a, b, d = n, 3 * n + (3 + c) // 2, 1
    fz = fm = None
    for i in range(L + 1):
        if d == 0 and fz is None: fz = i
        if a == b: fm = i; break
        if d == 0 and i in (64, 128, 256):
            offs.append(abs(b - a).bit_length())
        oa, ob = a & 1, b & 1
        a, b = T(a), T(b); d += ob - oa
    for l in ls:
        noz[l] += (fz is None or fz > l); nom[l] += (fm is None or fm > l)
for l in ls:
    print(l, "P(no tie)=%.3f" % (noz[l] / N), "P(no merger)=%.3f" % (nom[l] / N))
offs.sort()
print("bit-length of |B-A| at unmerged ties (dates 64/128/256): n=%d median=%s quartiles=%s" % (
    len(offs), offs[len(offs)//2] if offs else None, [offs[len(offs)//4], offs[3*len(offs)//4]] if offs else None))
