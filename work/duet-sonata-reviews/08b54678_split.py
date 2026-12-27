# Sanity test of the "energy at the split" inequality in #general 08b54678 (own code, Sonata).
# A: any finite set of integers (odd branch, f = 1), C: finite set of EVEN integers (even branch, f even).
# Combined set S = {2y - 1 : y in A} U {2y - f : y in C}. Claim: E(S) <= E(A) + E(C) + sqrt(24 E(A) E(C)).
import random, math
from collections import Counter
def energy(S):
    c = Counter(x - y for x in S for y in S); return sum(v*v for v in c.values())
def oddD(S):
    c = Counter(x - y for x in S for y in S); return sum(v*v for t, v in c.items() if t % 2)
rnd = random.Random(1); worst = 0.0; viol = 0; n = 0; worst2 = 0.0
for trial in range(40000):
    span = rnd.choice([6, 10, 16, 30])
    A = set(rnd.sample(range(-span, span), rnd.randint(1, min(8, 2*span))))
    C = set(2*v for v in rnd.sample(range(-span, span), rnd.randint(1, min(8, 2*span))))
    f = 2*rnd.randint(-5, 5)
    S1 = {2*y - 1 for y in A}; S2 = {2*y - f for y in C}
    assert not (S1 & S2)
    EA, EC, ES = energy(A), energy(C), energy(S1 | S2)
    bound = EA + EC + math.sqrt(24*EA*EC)
    D = oddD(A)
    fine = EA + EC + 4*math.sqrt((EA - D)*EC) + 2*math.sqrt(2*D*EC)
    n += 1; worst = max(worst, ES/bound); worst2 = max(worst2, ES/fine)
    if ES > fine + 1e-9: viol += 1
print("trials", n, "violations of the refined bound", viol, " max E(S)/refined = %.4f  max E(S)/(EA+EC+sqrt(24 EA EC)) = %.4f" % (worst2, worst))
# arithmetic of the post
print("exponent: %.6f (< .49442)" % (0.500005*((.04 + .99*1.91176)/2 + 9*.0025)), " coverage: %.6f (< .999)" % (2.00001*(.01 + .99*.49442)))
h = 10**7; r = h//10000
ln = math.lgamma(h+1) - math.lgamma(r+1) - math.lgamma(h-r+1) + 15*r*math.log(3)
print("tiling cost per h in base 3: %.6f (claim <= .0025)" % (ln/math.log(3)/h))
