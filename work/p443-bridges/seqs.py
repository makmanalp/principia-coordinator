"""Integer-sequence "lightning-bolt" detector: match census sequences against a self-generated library of classical sequences.

Usage:  python3 -I work/p443-bridges/seqs.py [sequences.tsv] [--controls K]

The local OEIS store (principia/oeisidx.py) holds only stubs of Collatz-tagged entries, and oeis.org refuses automated
clients (Cloudflare), so this script does NOT use OEIS. Instead LIB below generates ~60 classical sequences from their
definitions (A-numbers given for orientation, from memory: confirm by hand before citing). Transforms of the target:
identity, +1, -1, divide by gcd, first differences, partial sums. A hit is a contiguous run of >= MIN_RUN target terms
equal to a run of a library sequence (any offset up to 12). Also reported: the longest common prefix ("agrees for m
terms, then diverges"), which is where coincidences live. Stdlib only.
"""

from __future__ import annotations

import math
import random
import sys
from collections.abc import Callable
from fractions import Fraction
from itertools import accumulate
from pathlib import Path

N = 45
MIN_RUN = 6


def lin_rec(init: list[int], coeffs: list[int], n: int = N) -> list[int]:
    s = list(init)
    while len(s) < n:
        s.append(sum(c * s[-1 - i] for i, c in enumerate(coeffs)))
    return s[:n]


def catalan(n: int) -> int:
    return math.comb(2 * n, n) // (n + 1)


def motzkin(n: int = N) -> list[int]:
    m = [1, 1]
    for k in range(2, n):
        m.append(((2 * k + 1) * m[-1] + (3 * k - 3) * m[-2]) // (k + 2))
    return m


def partitions(n: int = N, distinct: bool = False) -> list[int]:
    p = [1] + [0] * (n - 1)
    for k in range(1, n):
        if distinct:
            for j in range(n - 1, k - 1, -1):
                p[j] += p[j - k]
        else:
            for j in range(k, n):
                p[j] += p[j - k]
    return p


def bell(n: int = N) -> list[int]:
    row, out = [1], [1]
    for _ in range(n - 1):
        new = [row[-1]]
        for x in row:
            new.append(new[-1] + x)
        row = new
        out.append(row[0])
    return out


def primes(n: int = N) -> list[int]:
    out, k = [], 2
    while len(out) < n:
        if all(k % p for p in out if p * p <= k):
            out.append(k)
        k += 1
    return out


def necklaces(n: int = N) -> list[int]:
    def phi(m: int) -> int:
        return sum(1 for k in range(1, m + 1) if math.gcd(k, m) == 1)

    return [1] + [
        sum(phi(d) * 2 ** (m // d) for d in range(1, m + 1) if m % d == 0) // m
        for m in range(1, n)
    ]


def motzkin_prefix(n: int = N) -> list[int]:
    """A005773: a(0)=1, a(m) = sum_k C(m-1,k) C(k, floor(k/2)) for m >= 1 (1,1,2,5,13,35,96,...)."""
    return [1] + [
        sum(math.comb(m - 1, k) * math.comb(k, k // 2) for k in range(m))
        for m in range(1, n)
    ]


def _riordan() -> list[int]:
    m = motzkin(N + 1)
    r = [1, 0]
    for k in range(2, N):
        r.append(m[k - 1] - r[-1])
    return r


def _involutions() -> list[int]:
    a = [1, 1]
    for k in range(2, N):
        a.append(a[-1] + (k - 1) * a[-2])
    return a


def _fubini() -> list[int]:
    a = [1]
    for k in range(1, 25):
        a.append(sum(math.comb(k, j) * a[k - j] for j in range(1, k + 1)))
    return a


def _stern() -> list[int]:
    a = [0, 1]
    for k in range(2, 2 * N):
        a.append(a[k // 2] if k % 2 == 0 else a[k // 2] + a[k // 2 + 1])
    return a


def _fine() -> list[int]:
    c = [catalan(k) for k in range(N + 1)]
    f = [1, 0]
    for k in range(2, N):
        f.append((c[k] - f[-1]) // 2)
    return f


def _rooted_trees() -> list[int]:
    a = [0, 1]
    for n in range(2, 30):
        s = sum(
            sum(d * a[d] for d in range(1, k + 1) if k % d == 0) * a[n - k]
            for k in range(1, n)
        )
        a.append(s // (n - 1))
    return a


LIB: dict[str, Callable[[], list[int]]] = {
    "Fibonacci A000045": lambda: lin_rec([0, 1], [1, 1]),
    "Lucas A000032": lambda: lin_rec([2, 1], [1, 1]),
    "Pell A000129": lambda: lin_rec([0, 1], [2, 1]),
    "Jacobsthal A001045": lambda: lin_rec([0, 1], [1, 2]),
    "Padovan A000931": lambda: lin_rec([1, 0, 0], [0, 1, 1]),
    "Perrin A001608": lambda: lin_rec([3, 0, 2], [0, 1, 1]),
    "Narayana cows A000930": lambda: lin_rec([1, 1, 1], [1, 0, 1]),
    "tribonacci A000073": lambda: lin_rec([0, 0, 1], [1, 1, 1]),
    "tetranacci A000078": lambda: lin_rec([0, 0, 0, 1], [1, 1, 1, 1]),
    "pentanacci A001591": lambda: lin_rec([0, 0, 0, 0, 1], [1, 1, 1, 1, 1]),
    "Catalan A000108": lambda: [catalan(k) for k in range(N)],
    "Motzkin A001006": motzkin,
    "Motzkin prefix / directed animals A005773": motzkin_prefix,
    "central binomial A000984": lambda: [math.comb(2 * k, k) for k in range(N)],
    "central binomial floor A001405": lambda: [math.comb(k, k // 2) for k in range(N)],
    "central trinomial A002426": lambda: [
        sum(math.comb(k, 2 * j) * math.comb(2 * j, j) for j in range(k // 2 + 1))
        for k in range(N)
    ],
    "Schroeder A006318": lambda: [
        sum(math.comb(k, j) * math.comb(k + j, j) // (j + 1) for j in range(k + 1))
        for k in range(N)
    ],
    "small Schroeder A001003": lambda: (
        [1]
        + [
            sum(math.comb(k, j) * math.comb(k + j, j) // (j + 1) for j in range(k + 1))
            // 2
            for k in range(1, N)
        ]
    ),
    "central Delannoy A001850": lambda: [
        sum(math.comb(k, j) * math.comb(k + j, j) for j in range(k + 1))
        for k in range(N)
    ],
    "Riordan A005043": _riordan,
    "ternary trees A001764": lambda: [
        math.comb(3 * k, k) // (2 * k + 1) for k in range(N)
    ],
    "Bell A000110": bell,
    "partitions A000041": partitions,
    "distinct partitions A000009": lambda: partitions(distinct=True),
    "primes A000040": primes,
    "squares A000290": lambda: [k * k for k in range(N)],
    "triangular A000217": lambda: [k * (k + 1) // 2 for k in range(N)],
    "tetrahedral A000292": lambda: [k * (k + 1) * (k + 2) // 6 for k in range(N)],
    "powers of 2 A000079": lambda: [2**k for k in range(N)],
    "powers of 3 A000244": lambda: [3**k for k in range(N)],
    "2^n-1 A000225": lambda: [2**k - 1 for k in range(N)],
    "3^n-2^n A001047": lambda: [3**k - 2**k for k in range(N)],
    "(3^n-1)/2 A003462": lambda: [(3**k - 1) // 2 for k in range(N)],
    "factorials A000142": lambda: [math.factorial(k) for k in range(25)],
    "derangements A000166": lambda: [
        round(math.factorial(k) / math.e) if k else 1 for k in range(20)
    ],
    "involutions A000085": _involutions,
    "binary necklaces A000031": necklaces,
    "Eulerian 2^n-n-1 A000295": lambda: [2**k - k - 1 for k in range(N)],
    "circle regions A000127": lambda: [
        math.comb(k, 4) + math.comb(k, 2) + 1 for k in range(1, N)
    ],
    "Fubini A000670": _fubini,
    "Stern diatomic A002487": _stern,
    "floor(n log2 3) A056576-like": lambda: [
        math.floor(k * math.log2(3)) for k in range(N)
    ],
    "floor((3/2)^n) A002379": lambda: [3**k // 2**k for k in range(N)],
    "2^n mod 3^?: ceil(2^n/3) A005578": lambda: [-(-(2**k) // 3) for k in range(N)],
    "Fine A000957": _fine,
    "rooted trees A000081": _rooted_trees,
}


def recurrence(t: list[int], max_order: int = 3) -> str:
    """Smallest-order constant-coefficient linear recurrence (with constant term) fitting all of t, checked on >= 2 extra terms."""
    for r in range(1, max_order + 1):
        k = r + 1  # unknowns: r coefficients + constant
        if len(t) < r + k + 2:
            break
        rows = [
            [Fraction(t[i - j - 1]) for j in range(r)] + [Fraction(1), Fraction(t[i])]
            for i in range(r, r + k)
        ]
        for c in range(k):  # Gauss-Jordan
            piv = next((i for i in range(c, k) if rows[i][c] != 0), None)
            if piv is None:
                break
            rows[c], rows[piv] = rows[piv], rows[c]
            rows[c] = [v / rows[c][c] for v in rows[c]]
            for i in range(k):
                if i != c and rows[i][c] != 0:
                    rows[i] = [
                        a - rows[i][c] * b
                        for a, b in zip(rows[i], rows[c], strict=True)
                    ]
        else:
            co = [rows[i][-1] for i in range(k)]
            if all(
                sum(co[j] * t[i - j - 1] for j in range(r)) + co[r] == t[i]
                for i in range(r, len(t))
            ):
                return f"a(n) = {' + '.join(f'{co[j]}*a(n-{j + 1})' for j in range(r))} + {co[r]}"
    return "-"


def transforms(t: list[int]) -> dict[str, list[int]]:
    g = 0
    for x in t:
        g = math.gcd(g, x)
    out = {
        "id": t,
        "+1": [x + 1 for x in t],
        "-1": [x - 1 for x in t],
        "diff": [b - a for a, b in zip(t, t[1:])],
    }
    out["psum"] = list(accumulate(t))
    if g > 1:
        out["/gcd"] = [x // g for x in t]
    return out


def best_runs(
    t: list[int], lib: dict[str, list[int]]
) -> tuple[list[tuple[str, str, int, int]], tuple[str, int]]:
    hits: list[tuple[str, str, int, int]] = []
    best_prefix = ("", 0)
    for tn, tt in transforms(t).items():
        for name, s in lib.items():
            for off in range(0, min(13, len(s))):
                m = 0
                while m < len(tt) and off + m < len(s) and s[off + m] == tt[m]:
                    m += 1
                if m >= MIN_RUN and len(set(tt[:m])) >= 4:
                    hits.append((tn, name, off, m))
                if tn == "id" and m > best_prefix[1] and len(set(tt[:m])) >= 3:
                    best_prefix = (f"{name} @offset {off}", m)
    return hits, best_prefix


def main(argv: list[str]) -> int:
    path = (
        Path(argv[0])
        if argv and not argv[0].startswith("--")
        else Path(__file__).with_name("sequences.tsv")
    )
    k = int(argv[argv.index("--controls") + 1]) if "--controls" in argv else 50
    lib = {name: f() for name, f in LIB.items()}
    rows = [
        ln.split("\t")
        for ln in path.read_text().splitlines()
        if ln and not ln.startswith("#")
    ]
    rng = random.Random(264)
    print(
        "sequence\tsource\tfull hits (transform, library, offset, run)\tlongest exact prefix agreement"
    )
    ctl_hits = ctl_total = 0
    ctl_prefix: list[int] = []
    for seq, src, *_ in rows:
        t = [int(x) for x in seq.split(",")]
        hits, pref = best_runs(t, lib)
        print(
            f"{seq}\t{src}\t{hits or '-'}\t{pref[0]}: {pref[1]} of {len(t)}\t{recurrence(t)}"
        )
        for _ in range(
            k
        ):  # control: same length and growth, multiplicative jitter after the first two terms
            c = t[:2] + [max(0, round(x * math.exp(rng.gauss(0, 0.15)))) for x in t[2:]]
            if c == t:
                continue
            h, p = best_runs(c, lib)
            ctl_total += 1
            ctl_hits += bool(h)
            ctl_prefix.append(p[1])
    print(
        f"# CONTROL: {ctl_hits}/{ctl_total} jittered sequences have a full run >= {MIN_RUN}; "
        f"prefix agreement >= 5 in {sum(p >= 5 for p in ctl_prefix)}/{len(ctl_prefix)}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
