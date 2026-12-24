"""Integer-sequence "lightning-bolt" detector: match census sequences against a self-generated library of classical sequences.

Usage:  python3 -I work/p443-bridges/seqs.py [sequences.tsv] [--controls K]

The local OEIS store (principia/oeisidx.py) holds only stubs of Collatz-tagged entries, and oeis.org refuses automated
clients (Cloudflare), so this script does NOT use OEIS. Instead LIB below generates ~60 classical sequences from their
definitions (A-numbers given for orientation, from memory: confirm by hand before citing). With --oeis it searches a
local OEIS dump instead (see "OEIS mode" below). Transforms of the target:
identity, +1, -1, divide by gcd, first differences, partial sums. A hit is a contiguous run of >= MIN_RUN target terms
equal to a run of a library sequence (any offset up to 12). Also reported: the longest common prefix ("agrees for m
terms, then diverges"), which is where coincidences live. Stdlib only.

OEIS mode:  uv run python work/p443-bridges/seqs.py --oeis work/data/oeis "1,2,5,14,42,132" [--controls K] [--top N]
            (or a sequences.tsv instead of the terms)
DIR holds stripped.gz and names.gz (local only, gitignored: never commit or republish the dumps; OEIS content is
CC BY-SA 4.0, cite A-numbers). A hit is >= MIN_RUN consecutive (transformed) target terms, with >= 4 distinct values,
appearing contiguously anywhere in an OEIS sequence. The dump is streamed once against an index of the queries' own
windows, so memory stays small. --controls K also reruns K copies of each target with one term jittered.
"""

from __future__ import annotations

import gzip
import math
import random
import re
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


Match = tuple[
    int, int, int
]  # run length, start in our transformed terms, start in the OEIS terms
Hits = dict[tuple[str, str], Match]  # (transform, A-number) -> longest match


def oeis_scan(oeis_dir: Path, queries: list[list[int]]) -> list[Hits]:
    """Longest contiguous match of every transform of every query against every sequence in stripped.gz."""
    index: dict[tuple[str, ...], list[tuple[int, str, int, list[str]]]] = {}
    for q, t in enumerate(queries):
        for tn, tt in transforms(t).items():
            st = [str(x) for x in tt]
            for i in range(len(st) - MIN_RUN + 1):
                index.setdefault(tuple(st[i : i + MIN_RUN]), []).append((q, tn, i, st))
    out: list[Hits] = [{} for _ in queries]
    with gzip.open(oeis_dir / "stripped.gz", "rt", encoding="utf-8") as fh:
        for line in fh:
            if not line.startswith("A"):
                continue
            aid, _, body = line.partition(" ,")
            s = body.rstrip(",\n").split(",")
            for j in range(len(s) - MIN_RUN + 1):
                found = index.get(tuple(s[j : j + MIN_RUN]))
                if found is None:
                    continue
                for q, tn, i, st in found:
                    if i and j and st[i - 1] == s[j - 1]:
                        continue  # counted from the earlier start
                    m = MIN_RUN
                    while i + m < len(st) and j + m < len(s) and st[i + m] == s[j + m]:
                        m += 1
                    if (
                        len(set(st[i : i + m])) >= 4
                        and m > out[q].get((tn, aid), (0, 0, 0))[0]
                    ):
                        out[q][tn, aid] = (m, i, j)
    return out


def oeis_names(oeis_dir: Path, wanted: set[str]) -> dict[str, str]:
    names: dict[str, str] = {}
    with gzip.open(oeis_dir / "names.gz", "rt", encoding="utf-8") as fh:
        for line in fh:
            aid, _, name = line.rstrip("\n").partition(" ")
            if aid in wanted:
                names[aid] = name
    return names


def jitter_one(t: list[int], rng: random.Random) -> list[int]:
    """Copy of t with one term changed by a small relative amount (at least 1)."""
    c = list(t)
    i = rng.randrange(len(c))
    step = max(1, round(abs(c[i]) * rng.uniform(0.02, 0.15)))
    c[i] += step if c[i] - step < 0 or rng.random() < 0.5 else -step
    return c


def oeis_main(
    oeis_dir: Path, rows: list[tuple[str, str]], k: int, top: int
) -> list[str]:
    targets = [[int(x) for x in seq.split(",")] for seq, _ in rows]
    rng = random.Random(264)
    copies = [(q, jitter_one(t, rng)) for q, t in enumerate(targets) for _ in range(k)]
    res = oeis_scan(oeis_dir, targets + [c for _, c in copies])
    ranked = [
        sorted(h.items(), key=lambda kv: (-kv[1][0], kv[1][1], kv[0][1]))
        for h in res[: len(rows)]
    ]
    names = oeis_names(oeis_dir, {aid for r in ranked for (_, aid), _ in r[:top]})
    out: list[str] = []
    for (seq, src), t, r in zip(rows, targets, ranked):
        out.append(f"== {seq}  [{src}]  {len(t)} terms; {len(r)} (transform, A) hits")
        for (tn, aid), (m, i, j) in r[:top]:
            n = len(transforms(t)[tn])
            out.append(
                f"  {aid}  {tn:5s} {m}/{n} terms (ours from {i}, theirs from {j})  {names.get(aid, '?')[:150]}"
            )
    if copies:
        hit = {"any >= MIN_RUN": 0, "all terms": 0, "as long as the original": 0}
        per = [[0, 0, 0, 0] for _ in rows]
        for (q, c), h in zip(copies, res[len(rows) :]):
            lens = {tn: len(v) for tn, v in transforms(c).items()}
            best = max((v[0] for v in h.values()), default=0)
            flags = (
                best >= MIN_RUN,
                any(v[0] == lens[tn] for (tn, _), v in h.items()),
                best > 0 and best >= max((v[0] for v in res[q].values()), default=0),
            )
            for n_, (key, f) in enumerate(zip(hit, flags)):
                hit[key] += f
                per[q][n_] += f
            per[q][3] += 1
        out.append(
            f"# CONTROL (one term jittered, {len(copies)} copies): "
            + "; ".join(f"{key}: {v}/{len(copies)}" for key, v in hit.items())
        )
        for (seq, src), p_ in zip(rows, per):
            out.append(
                f"#   {src}: any {p_[0]}/{p_[3]}, all terms {p_[1]}/{p_[3]}, as long as original {p_[2]}/{p_[3]}"
            )
    return out


def main(argv: list[str]) -> int:
    if "--oeis" in argv:
        args = list(argv)
        opts: dict[str, str] = {}
        for flag in ("--oeis", "--controls", "--top"):
            if flag in args:
                i = args.index(flag)
                opts[flag] = args.pop(i + 1)
                args.pop(i)
        target = args[0] if args else str(Path(__file__).with_name("sequences.tsv"))
        if re.fullmatch(r"\s*-?\d+(\s*,\s*-?\d+)+\s*", target):
            rows = [(target.replace(" ", ""), "argv")]
        else:
            rows = [
                (f[0], f[1])
                for ln in Path(target).read_text().splitlines()
                if ln and not ln.startswith("#") and (f := ln.split("\t"))
            ]
        if short := [s for s, _ in rows if s.count(",") + 1 < MIN_RUN]:
            print(f"need at least {MIN_RUN} terms: {short}", file=sys.stderr)
            return 2
        print(
            "\n".join(
                oeis_main(
                    Path(opts["--oeis"]),
                    rows,
                    int(opts.get("--controls", "0")),
                    int(opts.get("--top", "8")),
                )
            )
        )
        return 0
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
