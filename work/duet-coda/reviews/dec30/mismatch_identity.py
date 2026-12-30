"""Coda: exhaustive test of the mismatch-ratio identity in alfredrossi 141883bc on primitive binary words.
b: word of length S, weight K (0<K<S), primitive. J(i) = ones in b[0..i) extended by J(i+S)=J(i)+K.
For nonzero shifts A,B mod S (A != B): M_A = {i : b_{i+A} != b_i}. Conditions: M_A, M_B disjoint;
J(i+A)-J(i) constant (=U) on M_B; J(i+B)-J(i) constant (=V) on M_A. With r = S U - K A, s = S V - K B both nonzero,
d = gcd(r, s, U B - V A): claim (E(A),E(B),E(A-B)) = (2m/d)(|r|,|s|,|r|+|s|) for an integer m > 0."""
import sys
from math import gcd
from itertools import product
def primitive(w):
    S = len(w)
    return all(w != w[k:] + w[:k] for k in range(1, S) if S % k == 0)
tot = hold = bad = 0; ex = []
for S in range(2, int(sys.argv[1]) + 1):
    for w in product((0, 1), repeat=S):
        K = sum(w)
        if K == 0 or K == S or not primitive(w): continue
        pre = [0]
        for x in w: pre.append(pre[-1] + x)
        J = lambda i: pre[i % S] + (i // S) * K
        M = {A: {i for i in range(S) if w[(i + A) % S] != w[i]} for A in range(1, S)}
        for A in range(1, S):
            for B in range(1, S):
                if A == B: continue
                tot += 1
                MA, MB = M[A], M[B]
                if MA & MB: continue
                Us = {J(i + A) - J(i) for i in MB}; Vs = {J(i + B) - J(i) for i in MA}
                if len(Us) != 1 or len(Vs) != 1: continue
                U, V = Us.pop(), Vs.pop()
                r, s = S * U - K * A, S * V - K * B
                if r == 0 or s == 0: continue
                hold += 1
                d = gcd(gcd(r, s), U * B - V * A)
                EA, EB, EAB = len(MA), len(MB), len(M[(A - B) % S]) if (A - B) % S else 0
                base = (abs(r), abs(s), abs(r) + abs(s))
                # find m with (EA,EB,EAB) = (2m/d) * base
                ok = False
                if EA * d % (2 * abs(r)) == 0:
                    m = EA * d // (2 * abs(r))
                    ok = m > 0 and (EA, EB, EAB) == tuple(2 * m * x // d for x in base) and all((2 * m * x) % d == 0 for x in base)
                if not ok:
                    bad += 1
                    if len(ex) < 5: ex.append((''.join(map(str, w)), A, B, U, V, r, s, d, (EA, EB, EAB)))
    print(f"S<={S}: shift pairs {tot}, conditions met {hold}, identity failures {bad}", flush=True)
for e in ex: print("FAIL", e)
