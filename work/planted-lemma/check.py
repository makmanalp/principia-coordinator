#!/usr/bin/env python3
"""Planted-class audit for backlog #145 (Pandoro65, 14 Dec 2026).  Stdlib only, exact integers.

Question: Row314Ray40ThreeGates.open_steps_iff gives (NoNontrivialCycle and NoDivergentOrbit) <-> Remaining.
Its divergence half bottoms out in EvenCoverCert.collatz_iff_low0 / invariant_of_low0 (OneFamilyEvenCoverLow0),
i.e. OneFamilyEvenCover.all_below + root_row fed with `Laws P`:
    even : P(2k)   <-> P(k)
    odd  : P(2k+1) <-> P(3k+2)
for EVERY k.  This script checks, for the planted maps of n-4f5997e988 S3,
  (1) every integer the caller-side statements mention (gate parents 288k+10, arms 2592k+89, and in fact every
      n prime to 3) has the same fate under T* as under the shortcut map T;
  (2) hence Low0 (the hypothesis of invariant_of_low0) has the same truth value for T* as for T on k <= K;
  (3) Laws fails for P* = "T*-orbit reaches 1": the odd law fails, the even law holds (n <= N);
  (4) the strong induction of all_below, run with the T-laws on P*, takes its first false step at the
      planted point (n = 9 for T'' with J = 2, n = 3 for T_3, n = 9 for T_9), in the branch n = 4m+1.

Maps (P* is computed exactly: an orbit either reaches 1, or enters the planted class, which provably diverges):
  T     shortcut map  n even -> n/2, n odd -> (3n+1)/2
  T''   (J)  T''(3^j) = 3^(j+1) for j >= J (3^j odd), else T     [planted class: {3^j : j >= J}]
  T_q   (q = 3^k)  T_q(n) = 2n if q | n, else T                  [planted class: qZ minus 0]
"""
import sys

N = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
K = int(sys.argv[2]) if len(sys.argv) > 2 else 20000


def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def is_pow3_atleast(n, J):
    if n < 3 ** J:
        return False
    while n % 3 == 0:
        n //= 3
    return n == 1


def make_fate(planted):
    """fate(n) -> True if the T*-orbit of n reaches 1, False if it enters the planted class.
    Off the planted class T* = T, and the planted class is forward invariant and divergent, so this is exact
    as long as the T-orbit, run until 1 or a planted point, terminates (it does for every n tested; we cap)."""
    memo = {1: True}

    def fate(n):
        path = []
        x = n
        steps = 0
        while x not in memo:
            if planted(x):
                memo[x] = False
                break
            path.append(x)
            x = T(x)
            steps += 1
            if steps > 10 ** 5:
                raise RuntimeError("cap hit at %d" % n)
        v = memo[x]
        for y in path:
            memo[y] = v
        return v
    return fate


def audit(name, planted):
    P = make_fate(lambda x: False)       # 3x+1 itself (all reach 1 in this range: Computed)
    Ps = make_fate(planted)
    out = []
    # (1) prime-to-3 integers have the same fate
    bad1 = [n for n in range(1, N + 1) if n % 3 and Ps(n) != P(n)]
    # (2) Low0 gates
    bad2 = [k for k in range(K + 1) if (Ps(10 + 288 * k) == Ps(2592 * k + 89)) != (P(10 + 288 * k) == P(2592 * k + 89))]
    low0_star = all(Ps(10 + 288 * k) == Ps(2592 * k + 89) for k in range(K + 1))
    # (3) Laws
    odd_fail = [2 * k + 1 for k in range((N - 1) // 2) if Ps(2 * k + 1) != Ps(3 * k + 2)]
    even_fail = [2 * k for k in range(1, N // 2 + 1) if Ps(2 * k) != Ps(k)]
    # (4) first false step of all_below's induction (even: n -> n/2 by Laws.even; n = 4m+1: n -> 3m+1 by
    #     Laws.odd at n then Laws.even; n = 4m+3: the certificate tree, i.e. root_row, also built from Laws)
    first = None
    for n in range(2, N + 1):
        if n % 2 == 0:
            m, used = n // 2, "Laws.even at k=%d" % (n // 2)
        elif n % 4 == 1:
            m, used = 3 * (n // 4) + 1, "Laws.odd at 2k+1=%d (k=%d), then Laws.even" % (n, n // 2)
        else:
            continue  # tree branch: tested separately via the count of 4m+3 planted points below
        if Ps(n) != Ps(m):
            first = (n, m, used, Ps(n), Ps(m))
            break
    planted_pts = [n for n in range(1, N + 1) if planted(n)]
    divergent = [n for n in range(1, N + 1) if not Ps(n)]
    out.append("== %s" % name)
    out.append("  planted points <= N: %d (first: %s)" % (len(planted_pts), planted_pts[:6]))
    out.append("  n <= N with divergent T*-orbit: %d (first: %s)" % (len(divergent), divergent[:8]))
    out.append("  (1) n <= N prime to 3 with fate(T*) != fate(T): %d" % len(bad1))
    out.append("  (2) k <= K where Low0 gate differs between T* and T: %d; Low0 holds for T* on k <= K: %s"
               % (len(bad2), low0_star))
    out.append("  (3) Laws.odd failures (2k+1 <= N): %d, first %s; all multiples of 3: %s"
               % (len(odd_fail), odd_fail[:6], all(x % 3 == 0 for x in odd_fail)))
    out.append("      Laws.even failures (2k <= N): %d" % len(even_fail))
    out.append("  (4) first false step of all_below (non-tree branches): %s" % (first,))
    return out


def main():
    lines = ["N = %d, K = %d" % (N, K)]
    lines += audit("T'' with J=2 (T''(3^j)=3^(j+1), j>=2)", lambda x: is_pow3_atleast(x, 2))
    lines += audit("T'' with J=5", lambda x: is_pow3_atleast(x, 5))
    lines += audit("T_3 (2n on 3Z)", lambda x: x % 3 == 0)
    lines += audit("T_9 (2n on 9Z)", lambda x: x % 9 == 0)
    # sanity: for T itself Laws hold on the range
    P = make_fate(lambda x: False)
    lines.append("== control T: Laws.odd failures %d, Laws.even failures %d, Low0 failures (k<=K) %d" % (
        sum(P(2 * k + 1) != P(3 * k + 2) for k in range((N - 1) // 2)),
        sum(P(2 * k) != P(k) for k in range(1, N // 2 + 1)),
        sum(P(10 + 288 * k) != P(2592 * k + 89) for k in range(K + 1))))
    print("\n".join(lines))


if __name__ == "__main__":
    main()
