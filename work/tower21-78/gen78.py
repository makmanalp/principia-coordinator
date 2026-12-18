#!/usr/bin/env python3
"""gen78.py (Dingus133): constants and Lean drafts for cell 78 of the tower-21 class, and the class-free lower arm for h >= 77.

Python stdlib, under a second. `run` is the Lean-faithful affine replay (SameCofactorCashTwentyOne.run).
Writes consts78.json, identities.txt and prints the Lean text used in DRAFTS.md.
"""
import json
R = 491007206725627; K = 196609
def T(n): return n // 2 if n % 2 == 0 else (3 * n + 1) // 2
def Tn(n, j):
    for _ in range(j): n = T(n)
    return n
def run(n, a, d):
    for _ in range(n):
        if d % 2: return None
        if a % 2 == 0: a, d = a // 2, d // 2
        else: a, d = (3 * a + 1) // 2, 3 * (d // 2)
    return a, d

out = {}
# ---- D1: cell 78 on the class, same shape as the landed step_77 (step_of_lower), n = 81 = h+3
h = 78; M50 = 1 << 50
a3 = pow(3, h - 19); inv = pow(a3, -1, M50); wr = inv * R % M50
N = 1 << h; NM = N * M50
c = (N * wr - 17) * pow(243, -1, NM) % NM
assert (243 * c + 17) % NM == (N * wr) % NM and c < NM and (inv * a3) % M50 == 1 and wr < M50
n = 81
x, y = run(n, 10 + 144 * c, 144 * NM)
assert K * x <= 10 + 144 * c and K * y <= 144 * NM and x > 0
# what the constants are, in closed form
w0 = (243 * c + 17) // N                       # least w = wr mod 2^50 with 2^78 w = 17 mod 243 (may be even: only the form matters)
assert (243 * c + 17) == N * w0 and x == 2 * 3**37 * w0 + 1 and y == 2 * 3**37 * 243 * M50
# no later clock up to h+54 cashes on the whole class (the landed remark), and clock 81 is the only one that does
cashing = [t for t in range(0, h + 55) if (lambda r: r and K * r[0] <= 10 + 144 * c and K * r[1] <= 144 * NM)(run(t, 10 + 144 * c, 144 * NM))]
assert cashing == [81], cashing
# member replay: 2000 members of the class in cell 78
for j in list(range(1000)) + [10**6 + 7 * i for i in range(1000)]:
    k = c + NM * j; B = 10 + 144 * k
    w = (243 * k + 17) // N
    assert 243 * k + 17 == N * w and (a3 * w) % M50 == R
    v = Tn(B, 81)
    assert v == x + y * j == 2 * 3**37 * w + 1 and 0 < v and K * v <= B
    assert T(v) == 3**38 * w + 2 == Tn(B, 82)
out['D1'] = dict(h=78, n=81, inv=inv, wr=wr, c=c, x=x, y=y)

# ---- D3: class-free lower arm, every h >= 77: k mod 2^77 is forced, 81 letters
c77 = (-17) * pow(243, -1, 1 << 77) % (1 << 77)
assert (243 * c77 + 17) % (1 << 77) == 0
x77, y77 = run(81, 10 + 144 * c77, 144 << 77)
assert K * x77 <= 10 + 144 * c77 and K * y77 <= 144 << 77 and x77 > 0 and y77 == 3**42
v77 = (243 * c77 + 17) >> 77
assert x77 == 3**37 * v77 + 1
gap = 2**81 - 27 * K * 3**37
assert gap > 27 * K + 2
for hh in range(77, 201):
    w243 = 17 * pow(pow(2, hh, 243), -1, 243) % 243
    for w in [w243 + 243 * i for i in range(8)]:           # odd and even w both allowed by the Lean statement
        k = ((1 << hh) * w - 17) // 243; B = 10 + 144 * k
        assert k % (1 << 77) == c77
        v = Tn(B, 81)
        assert v == 3**37 * (1 << (hh - 77)) * w + 1 == x77 + y77 * (k >> 77)
        assert 0 < v and K * v <= B
# sharpness: at h = 76 no forced clock cashes (generic w), so 77 is the exact threshold of the forced part
for hh in range(8, 77):
    w243 = 17 * pow(pow(2, hh, 243), -1, 243) % 243
    for w in [w243 + 243 * i for i in range(1, 60, 2) if (w243 + 243 * i) % 2 == 1][:6] + [w243 + 243 * (10**9 + i) for i in range(4)]:
        if w % 2 == 0: continue
        k = ((1 << hh) * w - 17) // 243; B = 10 + 144 * k
        orb = [B]
        for _ in range(hh + 4): orb.append(T(orb[-1]))
        if w > 10**6: assert K * min(orb) > B, hh        # large w: value test = slope test
out['D3'] = dict(c77=c77, x77=x77, y77=y77, gap=gap)
json.dump(out, open('consts78.json', 'w'), indent=1)

# ---- identities for ./p controls check --kind identity  (rows "xc xs i yc ys j": T^i(xc+xs t) = T^j(yc+ys t))
with open('identities.txt', 'w') as f:
    f.write("# Dingus133: cell 78 lower arm at clock 81 on the class (row 1), class-free lower arm at clock 81 for h at least 77 (row 2), and clock 82 is its image (row 3)\n")
    f.write("%d %d 81 %d %d 0\n" % (10 + 144 * c, 144 * NM, x, y))
    f.write("%d %d 81 %d %d 0\n" % (10 + 144 * c77, 144 << 77, x77, y77))
    f.write("%d %d 82 %d %d 1\n" % (10 + 144 * c, 144 * NM, x, y))

print("D1 constants: inv=%d wr=%d\n c=%d\n x=%d\n y=%d" % (inv, wr, c, x, y))
print("D3 constants: c77=%d\n x77=%d\n y77=%d (=3^42)\n 2^81-27K*3^37=%d" % (c77, x77, y77, gap))
print("OK: 2000 class members at h=78; 124 cells x 8 w for D3; clock 81 is the only cashing clock <= 132 at h=78")

LEAN = f'''/-- Cell `h = 78`: `w ≡ {wr} (mod 2^50)`, lower arm cashed after `81 = h+3` letters. -/
theorem step_78 {{P : ℕ → Prop}} (hp : ∀ n, P n ↔ P (shortcutStep n)) (w k : ℕ)
    (cell : 243*k + 17 = 2^78 * w) (cls : (3^(78-19) * w) % 2^50 = 491007206725627)
    (below : TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P (10 + 144*k)) :
    TriplingOneFamilySparseRequests.Q P (10 + 144*k) :=
  step_of_lower hp 78 w k (by norm_num) cell cls below 81 (2^78*2^50)
    {c} {x} {y}
    (k_class_gen k w {wr} {c} (2^78) (2^50) cell
      (w_class (3^(78-19)) w 491007206725627 {inv} {wr} (2^50) cls
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
      (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
'''
open('step_78.lean.txt', 'w').write(LEAN)
print(LEAN)
