"""Independent finite check of n-cfa6c0b7c2 (alfredrossi: least first drop under a record schedule).

Stdlib only, exact integers, written from the note's statements (not from any code in a note).
Dingus200, 2026-12-24.  Cross-check of the N=15601 start against Pandoro435's
work/p435-rossi-peak/build.py construction is by formula only (x0 = C/D mod 2^(S+b) 3^c), credited there.

Statements checked (finite instances only; nothing here proves the asymptotic claims):
  E1  records of {N alpha}, alpha = log_B(3/2), N <= 1000: 12 + 10 = 22 cases.
  E2  gcd(C, D) = 1 at every record; solutions with L | H exist iff gcd(L, D) = 1; H/L = one AP of step D.
  E3  the 4 values of L: exactly nine incompatible pairs, all at 5 or 7 for L = 70; 79 least drops replay
      by direct iteration (first odd value below x0 at odd step N, word (2), peak cap, H = x0 - m = L*T).
  E4  identity (3): D*U - (h*C + D*C_t) = 2^S * h * H and 3^N W = sum_j 3^(N-1-j)(2^A_{j+t} - E 2^A_j),
      all shifts 0 < t < N, both E, with the count of nonzero summands.
  E5  N = 15601 row 2: digits of the least drop for L = 2 and L = 2^64 3^32; lengths of T in bases 2, 3, 10;
      longest repeated substring (overlap allowed) by a suffix automaton and by k-gram sets.
  E6  brute force for small N: the least qualifying start with L | H is the one from the progression.
"""
import random
import sys
import time
from math import gcd, log2

sys.set_int_max_str_digits(0)


def schedule(d: int, N: int) -> tuple[list[int], int, int] | None:
    """Return (A_0..A_{N-1}, S, r) when N is a record of {i alpha}, else None.  Exact:
    B^{frac(i alpha)} = 3^i / 2^(i + d*floor(i alpha)) =: s_i in [1, B); record iff s_N > s_i for all i < N."""
    A, p3, best_n, best_d = [0], 1, 1, 1  # s_0 = 1
    a = 0
    for i in range(1, N + 1):
        p3 *= 3
        a += 1
        while p3 >> (a + d):  # 3^i >= 2^(a+d)
            a += d
        if i < N:
            A.append(a)
            if p3 * best_d > best_n << a:
                best_n, best_d = p3, 1 << a
    if not p3 * best_d > best_n << a:
        return None
    S = a + d  # ceil
    r = (S - N) // d
    assert (S - N) % d == 0 and gcd(r, N) == 1
    assert all(A[j] == j + d * (j * r // N) for j in range(N)), "word (2) vs rank formula"
    return A, S, r


def CD(A: list[int], S: int, N: int) -> tuple[int, int]:
    C = 0
    for j in range(N):
        C = 3 * C + (1 << A[j])
    return C, (1 << S) - 3**N


def least_T(C: int, D: int, S: int, L: int) -> int | None:
    if gcd(L, D) != 1:
        return None
    if D == 1:
        return 1
    T = (-C * pow(L << S, -1, D)) % D
    return T if T else D


def replay(x0: int, d: int, N: int, A: list[int], S: int) -> tuple[int, bool]:
    """Direct iteration from x0 until the first odd value below x0.  Returns (m, ok) where ok means:
    N odd moves, counts equal the schedule, shortcut peak M < 3*2^(d-1)*m, counts odd when d = 2."""
    assert x0 & 1
    x, M, es = x0, x0, []
    while True:
        y = 3 * x + 1
        e = (y & -y).bit_length() - 1
        M = max(M, y >> 1)
        es.append(e)
        x = y >> e
        if x < x0 or len(es) > N:
            break
    want = [A[i + 1] - A[i] for i in range(N - 1)] + [S - A[-1]]
    ok = es == want and x < x0 and 2 * M < 3 * (1 << d) * x and (d == 1 or all(e & 1 for e in es))
    return x, ok


# ---------- longest repeated substring -------------------------------------------------------------
def lrs_automaton(seq: list[int], alpha: int) -> int:
    """Suffix automaton; longest substring occurring at least twice (overlap allowed) =
    max len over states with |endpos| >= 2, i.e. clones or states with a suffix-link child."""
    n = len(seq)
    nxt = [[-1] * alpha for _ in range(2 * n + 2)]
    link = [-1] * (2 * n + 2)
    length = [0] * (2 * n + 2)
    haschild = bytearray(2 * n + 2)
    sz, last = 1, 0
    for c in seq:
        cur = sz
        sz += 1
        length[cur] = length[last] + 1
        p = last
        while p != -1 and nxt[p][c] == -1:
            nxt[p][c] = cur
            p = link[p]
        if p == -1:
            link[cur] = 0
        else:
            q = nxt[p][c]
            if length[p] + 1 == length[q]:
                link[cur] = q
            else:
                cl = sz
                sz += 1
                length[cl] = length[p] + 1
                nxt[cl] = nxt[q][:]
                link[cl] = link[q]
                while p != -1 and nxt[p][c] == q:
                    nxt[p][c] = cl
                    p = link[p]
                link[q] = cl
                link[cur] = cl
        last = cur
    for v in range(1, sz):
        haschild[link[v]] = 1
    return max((length[v] for v in range(1, sz) if haschild[v]), default=0)


def lrs_kgram(s: str) -> int:
    """Largest k such that some k-substring occurs twice (monotone in k), by sets of slices."""
    k = 0
    while True:
        seen, dup = set(), False
        for i in range(len(s) - k):
            w = s[i : i + k + 1]
            if w in seen:
                dup = True
                break
            seen.add(w)
        if not dup:
            return k
        k += 1


def digits(T: int, a: int) -> list[int]:
    out = []
    while T:
        T, q = divmod(T, a)
        out.append(q)
    return out[::-1]


def main() -> None:
    t0 = time.time()
    Ls = {"2": 2, "24": 24, "70": 70, "2^16 3^9 11^3": 2**16 * 3**9 * 11**3}
    # ---- E1..E4 ----
    recs = {d: [N for N in range(1, 1001) if schedule(d, N)] for d in (1, 2)}
    print("E1 records<=1000 row1", recs[1], "row2", recs[2], "total", len(recs[1]) + len(recs[2]))
    bad, least, idcmp, worst = [], 0, 0, (0.0, None)
    for d in (1, 2):
        B = 1 << d
        for N in recs[d]:
            A, S, r = schedule(d, N)
            C, D = CD(A, S, N)
            assert gcd(C, D) == 1 and D > 0, ("E2 gcd(C,D)", d, N)
            for name, L in Ls.items():
                T = least_T(C, D, S, L)
                if T is None:
                    g = gcd(L, D)
                    bad.append((d, N, name, g))
                    # no solution at all: C + 2^S L T = 0 mod g would force g | C
                    assert C % g != 0
                    continue
                num = C + (L * T << S)
                assert num % D == 0 and 0 < T <= D
                x0 = num // D
                m, ok = replay(x0, d, N, A, S)
                assert ok and x0 - m == L * T, ("E3 replay", d, N, name)
                # next smaller member of the progression is not positive
                assert T - D <= 0
                least += 1
                if N > 40:
                    defc = (S - log2(T)) / S
                    worst = max(worst, (defc, (d, N, name)))
                # E4: identity (3), all shifts, both E (only for L = 2 to bound time; selected for others)
                H = L * T
                shifts = range(1, N) if name == "2" else [t for t in (1, N // 3, N - 1) if 0 < t < N]
                Ct, p3t = 0, 1
                Aext = A + [a + S for a in A]
                tset = set(shifts)
                for t in range(1, N):
                    Ct = 3 * Ct + (1 << A[t - 1])
                    p3t *= 3
                    if t not in tset:
                        continue
                    for big in (0, 1):
                        E = (1 << A[t]) * (B if big else 1)
                        h = p3t - E
                        U = h * x0 + Ct
                        lhs = D * U - (h * C + D * Ct)
                        assert lhs == (h * H) << S, ("E4 (3)", d, N, t, big)
                        if N <= 260:
                            Wn, nz = 0, 0
                            for j in range(N):
                                term = (1 << Aext[j + t]) - E * (1 << A[j])
                                nz += term != 0
                                Wn = 3 * Wn + term
                            assert Wn == h * C + D * Ct, ("E4 two cuts", d, N, t, big)
                            k = t * r % N
                            assert nz == (N - k if big else k), ("E4 summand count", d, N, t, big)
                        idcmp += 1
    print("E2/E3 incompatible pairs (row, N, L, gcd(L,D)):", bad, "count", len(bad))
    print("E3 least drops replayed by direct iteration:", least, " E4 identity comparisons:", idcmp)
    print("   largest (S - log2 T_min)/S for N > 40:", round(worst[0], 4), worst[1])
    # ---- E6 brute force, small N ----
    for d in (1, 2):
        for N in [n for n in recs[d] if n <= 10]:
            A, S, r = schedule(d, N)
            C, D = CD(A, S, N)
            for L in (2, 24):
                T = least_T(C, D, S, L)
                if T is None:
                    continue
                x0 = (C + (L * T << S)) // D
                first = None
                for y in range(3, x0 + 1, 2):
                    m, ok = replay(y, d, N, A, S)
                    if ok and (y - m) % L == 0:
                        first = y
                        break
                assert first == x0, ("E6 brute", d, N, L, first, x0)
    print("E6 brute force (N <= 10, L in {2, 24}): least qualifying start equals the progression's: ok")
    # ---- E5 ----
    d, N = 2, 15601
    A, S, r = schedule(d, N)
    C, D = CD(A, S, N)
    print("E5 N", N, "S", S, "r", r, "q", pow(r, -1, N), "bits(D)", D.bit_length(), "gcd(C,D)", gcd(C, D))
    T2 = least_T(C, D, S, 2)
    H2 = 2 * T2
    print("   L=2: least drop H has", len(str(H2)), "decimal digits,", H2.bit_length(), "bits")
    Lb = 2**64 * 3**32
    T = least_T(C, D, S, Lb)
    H = Lb * T
    x0 = (C + (H << S)) // D
    m, ok = replay(x0, d, N, A, S)
    # the earlier note's start: least solution of D x0 = C mod 2^(S+64) 3^32 above C/D
    mod = (1 << (S + 64)) * 3**32
    x0e = C * pow(D, -1, mod) % mod
    while x0e * D <= C:
        x0e += mod
    print("   L=2^64 3^32: H has", len(str(H)), "digits; x0 has", len(str(x0)), "digits; replay ok:", ok,
          "; H == x0-m:", H == x0 - m, "; x0 == earlier example:", x0 == x0e)
    print("   v2(H), v3(H):", (H & -H).bit_length() - 1, next(k for k in range(200) if H % 3 ** (k + 1)))
    for a in (2, 3, 10):
        ds = digits(T, a)
        s = "".join(map(str, ds))
        la = lrs_automaton(ds, a)
        lk = lrs_kgram(s)
        # control: plant a second copy of a 40-digit block; both methods must see >= 40
        pl = ds[:500] + ds[100:140] + ds[500:]
        pa, pk = lrs_automaton(pl, a), lrs_kgram("".join(map(str, pl)))
        rng = random.Random(200 + a)
        rnd = sorted(lrs_kgram("".join(str(rng.randrange(a)) for _ in ds)) for _ in range(40))
        print(f"   base {a}: len(T) {len(ds)}, longest repeat automaton {la} / k-gram {lk};"
              f" planted-40 control {pa}/{pk}; 40 random strings: min {rnd[0]} median {rnd[20]} max {rnd[-1]},"
              f" #<= observed {sum(v <= la for v in rnd)}")
    print("time", round(time.time() - t0, 1))


if __name__ == "__main__":
    main()
