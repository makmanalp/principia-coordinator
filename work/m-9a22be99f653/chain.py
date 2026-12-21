"""Second-ray cleanliness of chained excursions, fast integer engine (Pandoro257, part m-9a22be99f653).

Model (as in work/p249-second-rays, n-460da2f791): the map y -> (q*y + q - 2)/2^e on dyadic rationals, normalised so
that the fixed point of e = 1 is -1 (for q = 3 this is 3x+1 itself; 3x-1 is y = -x).  A trunk is a word
    gap(H_1) 1^k_1 gap(H_2) 1^k_2 ... gap(H_K) 1^k_K,   gap(H) = (2, H-1) for q = 3, (H+1) otherwise.
Launch j is the trunk started at exact -1 with the word from excursion j on (the k -> infinity limit of the run
before it).  Launch j is CLEAN if no trunk point P after launch j (up to the end of the trunk) is reached from -1
by a strictly longer word with first exponent >= 2.  By the fixed-cost lemma such a word has the same cost, so it
is cheaper by the length difference g at every earlier phase (SecondRayDescent: Y = (Z+1)/2^g - 1).

Lemma 2 of n-460da2f791: for P = m/2^L (m odd, L >= 1) and each length n there is at most one word, decoded
greedily from S = (2m + q^n)/(q-2) = sum_{i<n} q^(n-1-i) 2^(E_i), 0 = E_0 < ... < E_(n-1) < E = L + 1.

All arithmetic is exact (Python ints).  Memory: O(K * trunk length) ints; nothing is materialised.
"""

from __future__ import annotations

import resource
import sys
from dataclasses import dataclass, field

MEM_CAP = 3 * 1024**3  # hard rule: every process under 3 GB


def cap_memory(limit: int = MEM_CAP) -> None:
    """Enforce the address-space cap where the OS allows it (macOS may ignore RLIMIT_AS; we also keep state tiny)."""
    try:
        resource.setrlimit(resource.RLIMIT_AS, (limit, limit))
    except (ValueError, OSError):
        pass


def v2(x: int) -> int:
    return (x & -x).bit_length() - 1


class Pow:
    """Cached powers of q."""

    def __init__(self, q: int) -> None:
        self.q = q
        self.p = [1]

    def __getitem__(self, n: int) -> int:
        while len(self.p) <= n:
            self.p.append(self.p[-1] * self.q)
        return self.p[n]


def gap(H: int, q: int) -> list[int]:
    return [2, H - 1] if q == 3 else [H + 1]


def step(m: int, L: int, e: int, q: int) -> tuple[int, int]:
    """y = m/2^L  ->  (q*y + q - 2)/2^e, reduced (m odd unless the value is an integer)."""
    num = q * m + (q - 2) * (1 << L)
    L2 = L + e
    if num == 0:
        return 0, 0
    s = min(v2(num), L2)
    return num >> s, L2 - s


def longest_word(m: int, L: int, t: int, pw: Pow) -> int:
    """Largest length n > t of a word from -1 (first exponent >= 2) reaching m/2^L, or 0 if none."""
    if L < 1:
        return 0
    q = pw.q
    E = L + 1
    best = 0
    # Size bound (Proved): E_1 >= 2 and E_i >= E_(i-1) + 1 give (q-2) S >= (q-2) q^(n-1) + 4 (q^(n-1) - 2^(n-1)),
    # with (q-2) S = 2m + q^n.  The gap grows with n, so the first failure ends the scan.
    for n in range(t + 1, E):
        if 2 * m + pw[n] < (q - 2) * pw[n - 1] + 4 * (pw[n - 1] - (1 << (n - 1))):
            break
        num = 2 * m + pw[n]
        if num % (q - 2):
            continue
        S = num // (q - 2)
        ecur = 0
        ok = True
        for i in range(n - 1):
            d = S - pw[n - 1 - i]
            if d <= 0:
                ok = False
                break
            e = v2(d)
            if i == 0 and e < 2:
                ok = False
                break
            ecur += e
            if ecur >= E:
                ok = False
                break
            S = d >> e
        if ok and S == 1 and n >= 2:
            best = n
    return best


@dataclass
class Launch:
    """State of one launch: current point m/2^L and length t from the launch."""

    m: int = -1
    L: int = 0
    t: int = 0
    cut: bool = False


@dataclass
class Undercut:
    launch: int  # excursion index j of the launch
    at_exc: int  # excursion index containing the merge point
    pos: int  # position of the merge point inside that excursion's word (1-based)
    gain: int


@dataclass
class Trunk:
    q: int = 3
    spec: list[tuple[int, int]] = field(default_factory=list)
    launches: list[Launch] = field(default_factory=list)

    def extend(
        self, H: int, k: int, pw: Pow, stop_at_first: bool = True
    ) -> list[Undercut]:
        """Append one excursion; check every new point from every launch not yet undercut.

        Returns the FIRST merge point of each launch that becomes undercut here (a merge persists: the longer word
        reaches every later trunk point too, so later points of an undercut launch are not re-checked)."""
        idx = len(self.spec)
        self.spec.append((H, k))
        self.launches.append(Launch())
        word = gap(H, self.q) + [1] * k
        cuts: list[Undercut] = []
        for j, la in enumerate(self.launches):
            if la.cut:
                continue
            for pos, e in enumerate(word, 1):
                la.m, la.L = step(la.m, la.L, e, self.q)
                la.t += 1
                n = longest_word(la.m, la.L, la.t, pw)
                if n:
                    la.cut = True
                    cuts.append(Undercut(j, idx, pos, n - la.t))
                    if stop_at_first:
                        return cuts
                    break
        return cuts

    def copy(self) -> Trunk:
        return Trunk(
            self.q,
            list(self.spec),
            [Launch(la.m, la.L, la.t, la.cut) for la in self.launches],
        )


def full_check(spec: list[tuple[int, int]], q: int = 3) -> list[Undercut]:
    pw = Pow(q)
    tr = Trunk(q)
    out: list[Undercut] = []
    for H, k in spec:
        out += tr.extend(H, k, pw, stop_at_first=False)
    return out


if __name__ == "__main__":
    cap_memory()
    spec = [tuple(int(v) for v in p.split(",")) for p in sys.argv[1].split()]
    qq = int(sys.argv[2]) if len(sys.argv) > 2 else 3
    for u in full_check([(a, b) for a, b in spec], qq):
        print(u)
