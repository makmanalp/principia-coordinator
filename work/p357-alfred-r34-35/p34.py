"""Independent checks of alfredrossi part 34 (n-bbcd8f9aa0) sections 1, 3, 4. Pandoro357. Stdlib only."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction
from math import gcd, log
sys.set_int_max_str_digits(100000)
from cycles import find_cycles, ks, odd_succ




def flog2(p: int, q: int) -> int:
    k = p.bit_length() - q.bit_length()
    if k >= 0:
        if p < (q << k):
            k -= 1
    elif (p << -k) < q:
        k -= 1
    return k


def T(n: int) -> int:
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


print("== 1. reversal lemma, exhaustive: odd x<=4095, r=1..12, odd h<=8191 ==")
bad = 0
rev_types: dict[tuple[int, int], int] = {}
for x in range(1, 4096, 2):
    for r in range(1, 13):
        for h in range(1, 8192, 2):
            y = (x << r) + h
            if (3 * y + 1) < ((3 * x + 1) << r):  # G reversal (strict; equality impossible by oddness except r=2,h=1)
                if 9 * x >= y:  # inside a ninefold window [x, 9x]
                    rev_types[(r, h)] = rev_types.get((r, h), 0) + 1
            if (3 * y + 1) == ((3 * x + 1) << r):
                rev_types[("eq", r, h)] = rev_types.get(("eq", r, h), 0) + 1
print("reversal/equality types with y<=9x:", rev_types)
ok = all(T(T(T(8 * x + 1))) == 9 * x + 2 and (9 * x + 2) % 2 == 1 for x in range(1, 100001, 2))
print("T^3(8x+1)=9x+2 odd for odd x<=10^5:", ok)

def G_monotone(d, O):
    b = min(O)
    reps = sorted((Fraction(x, 2 ** flog2(x, b)), x) for x in O)
    # check G increasing over two periods
    vals = [(q, x) for q, x in reps] + [(2 * q, x) for q, x in reps]
    Gv = [q / x * (3 * x + d) for q, x in vals]
    return all(Gv[i] < Gv[i + 1] for i in range(len(Gv) - 1))


print("\n== 2. worlds 3x+d: identity (*), crossing reading, ninefold lemma ==")
worlds = [d for d in range(-101, 102, 2) if d % 3 != 0]
tot_pairs = id_fail = cross_fail_pos = cross_fail_neg = 0
nine_diff = {}
nine_same = []
Gmono_fail_d1 = 0
gm_pairs = [0, 0]
for d in worlds:
    cycs = find_cycles(d, 5001, 60, primitive=False)
    info = [(c, *ks(c, d), min(c), max(c)) for c in cycs]
    for ia in range(len(info)):
        for ib in range(len(info)):
            if ia == ib:
                continue
            A, KA, SA, mA, PA = info[ia]
            B, KB, SB, mB, PB = info[ib]
            tot_pairs += 1
            fsum = 0
            for x in A:
                for y in B:
                    fsum += flog2(3 * x + d, 3 * y + d) - flog2(x, y)
            if fsum != SA * KB - KA * SB:
                id_fail += 1
            # crossing reading C(A,B)-C(B,A)
            def C(X, Y):
                c = 0
                for x in X:
                    for y in Y:
                        r = 1
                        while (x << r) < y:
                            if ((3 * x + d) << r) > 3 * y + d:
                                c += 1
                            r += 1
                return c
            if ia < ib:
                cdiff = C(A, B) - C(B, A)
                if cdiff != SA * KB - KA * SB:
                    if d > 0:
                        cross_fail_pos += 1
                    else:
                        cross_fail_neg += 1
                if G_monotone(d, A + B):
                    gm_pairs[0] += 1
                    if (KA, SA) != (KB, SB):
                        gm_pairs[1] += 1
                lo, hi = min(mA, mB), max(PA, PB)
                if hi <= 9 * lo:
                    if (KA, SA) != (KB, SB):
                        nine_diff.setdefault(d, []).append(((KA, SA, mA, PA), (KB, SB, mB, PB)))
                    else:
                        nine_same.append((d, A, B))
print(f"ordered pairs tested {tot_pairs}; floor-sum identity failures {id_fail}")
print(f"crossing-count reading C(A,B)-C(B,A) fails: d>0 {cross_fail_pos} pairs, d<0 {cross_fail_neg} pairs")
print("worlds with two cycles of DIFFERENT (K,S) in one ninefold interval (control must have teeth):")
print("  d values:", sorted(nine_diff), " count pairs:", sum(len(v) for v in nine_diff.values()))
for d in (-1, 5, 7, -5):
    print("  d=", d, nine_diff.get(d, [])[:2])
print("pairs with the SAME (K,S) in one ninefold interval:", len(nine_same))
print("unordered pairs with G_d increasing on the union:", gm_pairs[0], "; of these with different (K,S):", gm_pairs[1])
for dd in sorted(nine_diff):
    for a,b in nine_diff[dd][:3]:
        print("   ninefold different-(K,S) pair d=",dd,a,b)


def interlace(d, A, B):
    b = min(min(A), min(B))
    reps = []
    for tag, X in (("A", A), ("B", B)):
        for x in X:
            k = flog2(x, b)
            reps.append((Fraction(x, 2**k), tag))
    reps.sort()
    return "".join(t for _, t in reps)


for d, A, B in nine_same[:6]:
    print(f"  d={d} A={A} B={B} (K,S)={ks(A, d)} pattern={interlace(d, A, B)} G-monotone={G_monotone(d, A + B)}")

print("\n== 3. caps: least n with 2079*m*9^(n-1) >= 1000*X^2*8^(n-1) ==")
def cap(X, ms):
    n = 1
    while 2079 * ms * 9 ** (n - 1) < 1000 * X * X * 8 ** (n - 1):
        n += 1
    return n
for X, ms in ((10**20, 1), (10**200, 1), (10**20, 2**71), (10**200, 2**71)):
    # also with the exact bound 2+log_c(X^2/(3 m ln2)) in floats as a cross-check
    fl = 2 + max(0.0, (log(X * X) - log(3 * ms) - log(log(2))) / log(9 / 8))
    print(f"  X=10^{len(str(X))-1} m*={'2^71' if ms>1 else 1}: integer cap {cap(X, ms)}  (float form 2+log_c: {fl:.2f})")
# mutated constant must change the answer
print("  broken input: c=9/8 replaced by 8/7 (R=13.5*... wrong) gives", end=" ")
n = 1
while 2079 * 8 ** (n - 1) < 1000 * 10**40 * 7 ** (n - 1):
    n += 1
print(n, "(so the cap is sensitive to c)")

print("\n== 4. edge case in the 11 mod 36 step ==")
# x = 1 mod 4, x < 4m/3 - 2/9, with odd successor >= m: only x=(4m-1)/3 ?
viol = []
for m in range(1, 20001, 2):
    for x in range(m, (12 * m - 2) // 9 + 1, 2):
        if 9 * x + 2 >= 12 * m:
            continue
        if x % 4 == 1:
            s, _ = odd_succ(x, 1)
            if s >= m:
                viol.append((m, x, s, (9 * x + 2) % 4))
print("  (m,x) with x=1 mod 4, 9x+2<12m, succ(x)>=m: count", len(viol), "first", viol[:4])
print("  all have x=(4m-1)/3 and succ=m:", all(3 * x + 1 == 4 * m for m, x, s, _ in viol),
      "; 9x+2 = 12m-1 = 3 mod 4 (cannot be <= P_B<12m since then it is P_B, and a peak is 1 mod 4):",
      all(r == 3 for *_, r in viol))
