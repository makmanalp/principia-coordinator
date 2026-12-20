"""Stdlib reference for the predictor harness (Pandoro204, 20 Dec 2026).

World d: T_d(x) = x/2 (x even), (3x+d)/2 (x odd).  d = 1 is Collatz; d = -1, 5 and other odd d are controls.
Label byte per x (x < N): bits 0-5 = index of the terminal cycle (in order of discovery, x ascending),
bit 6 = orbit visits 5, 0xFF = unresolved (step cap or 64-bit overflow) or x = 0.
Hart normalization: AffineForm.norm (AffineCriterionBase) with T_d in place of T; for d = 1 this is the
Lean object, and binary_column_normalization (AffineBinaryColumns) says norm(2^k n + r) = (3^t, T^k(r)).
"""

from __future__ import annotations

UNRES = 0xFF
STEP_CAP = 10_000  # steps before switching to explicit cycle detection
BRENT_CAP = 1_000_000


def step(x: int, d: int) -> int:
    return x // 2 if x % 2 == 0 else (3 * x + d) // 2


def lean_norm(a: int, b: int, d: int = 1) -> tuple[int, int]:
    """Literal AffineForm.norm: while a is even apply stepEven (b even: halve; b odd: (3a/2, (3b+d)/2))."""
    while a % 2 == 0:
        a, b = (a // 2, b // 2) if b % 2 == 0 else (3 * (a // 2), (3 * b + d) // 2)
    return a, b


def column_norm(k: int, r: int, d: int = 1) -> tuple[int, int]:
    """norm(2^k n + r) via binary_column_normalization: (3^t, T^k(r)), t = odd steps among the first k."""
    t, y = 0, r
    for _ in range(k):
        t += y % 2
        y = step(y, d)
    return 3**t, y


def _cycle_min(y: int, d: int) -> int | None:
    """Brent: minimum of the cycle the orbit of y enters, or None within BRENT_CAP steps."""
    power = lam = 1
    tort, hare = y, step(y, d)
    while tort != hare:
        if power == lam:
            tort, power, lam = hare, power * 2, 0
        hare = step(hare, d)
        lam += 1
        if power > BRENT_CAP:
            return None
    m, z = hare, step(hare, d)
    while z != hare:
        m, z = min(m, z), step(z, d)
    return m


def labels_ref(n_max: int, d: int) -> tuple[bytearray, list[int]]:
    """Label bytes for 0 <= x < n_max and the list of cycle minima (index = cycle id)."""
    lab = bytearray([UNRES]) * n_max
    cycles: list[int] = []
    idx: dict[int, int] = {}

    def reg(m: int) -> int:
        if m not in idx:
            idx[m] = len(cycles)
            cycles.append(m)
        return idx[m]

    for x in range(1, n_max):
        y, v5, steps, out = x, x == 5, 0, UNRES
        while True:
            y = step(y, d)
            steps += 1
            v5 = v5 or y == 5
            if y >= 1 << 64 or y < 0:
                break
            if y < x:
                ly = lab[y]
                out = UNRES if ly == UNRES else (ly & 63) | (64 if v5 or ly & 64 else 0)
                break
            if y == x:
                out = reg(x) | (64 if v5 else 0)
                break
            if steps > STEP_CAP:
                # the orbit enters a cycle lying above x (or diverges past the cap)
                m = _cycle_min(y, d)
                if m is not None:
                    out = reg(m) | (64 if v5 else 0)
                break
        lab[x] = out if (out == UNRES or (out & 63) < 63) else UNRES
    return lab, cycles


def label_bits(lab: bytes | bytearray, cycles: list[int], name: str) -> bytes:
    """0/1 table for a label: reach1 (basin of the cycle 1 enters), basin<m>, five ([5|x]), avoid5.
    Unresolved x (0xFF) get 0 here; the harness counts every unresolved x as an error."""
    n = len(lab)
    if name == "five":
        return _five(n)
    if name == "avoid5":
        tab = bytes(0 if v == UNRES or v & 64 else 1 for v in range(256))
    elif name == "reach1" or name.startswith("basin"):
        want = lab[1] & 63 if name == "reach1" else cycles.index(int(name[5:]))
        tab = bytes(1 if v != UNRES and (v & 63) == want else 0 for v in range(256))
    else:
        raise ValueError(f"unknown label {name!r}")
    return bytes(lab).translate(tab)


def _five(n: int) -> bytes:
    """[5 | x] for 0 < x < n (x = 0 gets 0)."""
    t = bytearray((b"\x01" + b"\x00" * 4) * (n // 5 + 1))[:n]
    t[0] = 0
    return bytes(t)


def merge_depth_ref(k: int, r: int, s: int, j_max: int, d: int) -> bytearray:
    """md[n], n < 2^j_max: first depth i >= k at which the depth-i forms of the classes of 2^k n + r and
    2^k n + s coincide (equal T^i value and equal odd count), 255 if none by depth k + j_max.
    Class n mod 2^j survives at level j iff md[n] > k + j."""
    out = bytearray(1 << j_max)
    for n in range(1 << j_max):
        p, q, tp, tq, md = (n << k) + r, (n << k) + s, 0, 0, 255
        for i in range(1, k + j_max + 1):
            tp, tq = tp + p % 2, tq + q % 2
            p, q = step(p, d), step(q, d)
            if i >= k and p == q and tp == tq:
                md = i
                break
        out[n] = md
    return out
