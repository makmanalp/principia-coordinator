"""Independent check of n-eb4a34e3ce (first descents under a peak cap). Stdlib only.

Written from the note's statements, not from any code. Exact integer arithmetic for
record tests: {N a} vs {i a} with a = log_B(3/2) is decided by comparing powers of 2 and 3.
"""
from fractions import Fraction
import sys

CF = [int(t) for t in open(sys.argv[1]).read().split()[:40]] if __name__ == "__main__" else []  # log2 3 partial quotients


def convergents(cf):
    p0, q0, p1, q1 = 1, 0, cf[0], 1
    out = [(p1, q1, 0)]
    for k, a in enumerate(cf[1:], 1):
        for j in range(1, a + 1):  # semiconvergents then the convergent (j=a)
            out.append((p0 + j * p1, q0 + j * q1, k if j == a else -k))
        p0, q0, p1, q1 = p1, q1, p0 + a * p1, q0 + a * q1
    return out


def records(d, nmax):
    """Upper records of {N a}, a = (log2 3 - 1)/d, N <= nmax, exactly.
    {N a} = N a - floor(N a); B^{N a} = 3^N / 2^N.  frac compare via
    s_N = 3^N / 2^{N + d floor(N a)} in [1, B): record iff s_N > s_i for all i < N.
    Keep the current max as an exact (num, den) pair."""
    recs = []
    best = (1, 1)  # s_0 = 1
    p3, n = 1, 0
    A = 0  # exponent so that 1 <= 3^N / 2^A < 2^d
    for N in range(1, nmax + 1):
        p3 *= 3
        A = A + 1
        # A = N + d*floor(N a): adjust upward while 3^N >= 2^{A+d}... start from A_{N-1}+1
        while p3 >= (1 << (A + d)):
            A += d
        # s = p3 / 2^A ; compare to best
        bn, bd = best
        if p3 * bd > bn * (1 << A):
            recs.append(N)
            best = (p3, 1 << A)
    return recs


def brute(d, xmax, maxsteps=64):
    """All odd x0 in [3, xmax]: first odd value below x0, peak M over shortcut states,
    qualifying iff M < 3*2^d*m/2 (and all counts odd when d=2). Return dict N -> count,
    and any mismatch with the record-word formula."""
    from collections import Counter
    cnt, bad = Counter(), []
    for x0 in range(3, xmax + 1, 2):
        x, es, M, ok = x0, [], x0, True
        while True:
            y = 3 * x + 1
            M = max(M, y // 2)
            e = (y & -y).bit_length() - 1
            es.append(e)
            x = y >> e
            if x < x0:
                break
            if 2 * M >= 3 * (1 << d) * x0 or len(es) > maxsteps:  # peak already >= cap*m (m<x0)
                ok = False
                break
        if not ok:
            continue
        m = x
        if not (2 * M < 3 * (1 << d) * m):
            continue
        if d == 2 and any(e % 2 == 0 for e in es):
            continue
        cnt[len(es)] += 1
        bad.append((x0, tuple(es)))
    return cnt, bad


def word(d, N):
    """Counts from (2): A_i = i + d*floor(i a) for i<N, S = N + d*ceil(N a)."""
    As = []
    p3, A = 1, 0
    for i in range(N):
        if i > 0:
            p3 *= 3
            A += 1
            while p3 >= (1 << (A + d)):
                A += d
        As.append(A)
    p3 *= 3
    A += 1
    while p3 >= (1 << (A + d)):
        A += d
    S = A + d  # ceil = floor + 1 (irrational)
    return As, S


if __name__ == "__main__":
    import time
    t = time.time()
    r1 = records(1, 16000)
    r2 = records(2, 16000)
    print("row1 records <=15601:", len([n for n in r1 if n <= 15601]), r1[:40])
    print("row2 records <=15601:", len([n for n in r2 if n <= 15601]), r2)
    cv = convergents(CF)
    above = [(p, q, k) for p, q, k in cv if Fraction(p, q) > Fraction(0)  and q <= 16000]
    # one-sided approximations of log2 3 from above: compare 2^p vs 3^q
    up = [(p, q, k) for p, q, k in above if (1 << p) > 3 ** q]
    print("semiconv/conv from above (p,q,idx; idx>0 convergent):", [(q, k) for p, q, k in up])
    print("row1 == from-above denominators:", sorted(set(q for _, q, _ in up)) == r1)
    print("row2 subset of row1:", set(r2) <= set(r1), "row2 S-N even check:",
          [(N, word(2, N)[1]) for N in r2[-4:]])
    print("time", round(time.time() - t, 1))
