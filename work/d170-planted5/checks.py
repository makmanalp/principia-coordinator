"""Exact-integer checks for the d170 memo (stdlib).  Dingus170, 21 Dec 2026.
C1  one-bit lemma: in any one-point surgery T'(u) := v with u on the T-orbit of v,
    the set of starts that do not reach 1 under T' is {n : T-orbit of n visits u},
    whatever v is.  Checked by literal iteration, n < 2^14, several (u, v).
C2  slope gap: if the odd states among n, Tn, ..., T^(t-1) n are all >= 3 then
    2^t 3^J T^t(n) <= 10^J n  (J = odd departures).  Exhaustive n < 2^14 up to the
    first visit of 1.  Negative control: the planted cycle 5 -> 10 -> 5 violates it.
C3  forced cycles (translation lemma): for (q; L, K) with D = 2^L - q^K > 0,
    gcd(D, 2q) = 1 and D <= min(K, L-K) + 1, some word w has D | R_q(w).
    Checked by brute force for q in {3, 5, 7}, L <= 14; lists the cycles found.
    Also: for q = 3, D > min(K, L-K) + 1 for every 3 <= L <= 3000 except (2,1).
"""
from itertools import combinations
from math import gcd

def T(n: int) -> int:
    return n >> 1 if n % 2 == 0 else (3 * n + 1) >> 1

def c1() -> None:
    N = 1 << 14
    for u, vs in ((5, (10, 3)), (20, (9, 7, 13, 26)), (92, (47, 27, 61)), (8, (5, 3))):
        visits = []
        for n in range(1, N):
            y, hit = n, False
            while y != 1 and not hit:
                hit = y == u
                y = T(y)
            visits.append(hit or (u == 1))
        for v in vs:
            # u must lie on the T-orbit of v
            y, ok = v, False
            for _ in range(10000):
                if y == u:
                    ok = True
                    break
                y = T(y)
            assert ok, (u, v)
            diff = 0
            for n in range(1, N):
                y, seen = n, set()
                while y != 1 and y not in seen:
                    seen.add(y)
                    y = v if y == u else T(y)
                diff += (y != 1) != visits[n - 1]
            print(f"C1  T'({u}) := {v}: label differences from [visits {u}] on n < 2^14: {diff}")

def c2() -> None:
    bad = 0
    for n in range(2, 1 << 14):
        y, t, j = n, 0, 0
        while y != 1 and t < 400:
            if y & 1:
                j += 1
            y = T(y)
            t += 1
            # states so far (before y) avoided 1, so odd ones are >= 3
            if 2 ** t * 3 ** j * y > 10 ** j * n:
                bad += 1
    print(f"C2  slope gap 2^t 3^J T^t(n) <= 10^J n before the first visit of 1, n < 2^14: violations {bad}")
    # negative control: planted 5 -> 10 -> 5, one lap: t = 2, J = 1, start = end = 5
    print("C2  planted cycle 5 -> 10 -> 5 (t=2, J=1):", 2 ** 2 * 3 * 5, "<=", 10 * 5, "is", 2 ** 2 * 3 * 5 <= 10 * 5, "(rejected, as it must be)")
    for name, t, j in (("S20 lap (8,5)", 8, 5), ("N92 lap (54,34)", 54, 34)):
        print(f"C2  {name}: 2^t 3^J <= 10^J is {2 ** t * 3 ** j <= 10 ** j}; 3^J < 2^t is {3 ** j < 2 ** t}")

def c3() -> None:
    for q in (3, 5, 7):
        for L in range(2, 15):
            for K in range(1, L):
                D = 2 ** L - q ** K
                if D <= 0 or gcd(D, 2 * q) != 1:
                    continue
                if D > min(K, L - K) + 1:
                    continue
                roots = sorted({sum(q ** (K - 1 - j) * 2 ** a for j, a in enumerate(pos)) // D
                                for pos in combinations(range(L), K)
                                if sum(q ** (K - 1 - j) * 2 ** a for j, a in enumerate(pos)) % D == 0})
                print(f"C3  q={q} (L,K)=({L},{K}) D={D} <= {min(K, L - K) + 1}: integer cycle points {roots[:12]}")
                assert roots
    worst = None
    for L in range(3, 3001):
        p3, K = 3, 1
        while p3 < 2 ** L:
            D = 2 ** L - p3
            if D <= min(K, L - K) + 1:
                worst = (L, K, D)
            p3 *= 3
            K += 1
    print("C3  q=3: (L,K) with 3 <= L <= 3000 and 0 < D <= min(K, L-K)+1:", worst)

if __name__ == "__main__":
    c1(); c2(); c3()
