"""Exact checks of the first-contact structure behind anton's modular entry test (stdlib only).

C1: for 0 <= r < 2^d, T^d(r) < 3^{J_d(r)}  (so "least nonnegative residue" loses nothing).
C2: on orbit segments of 3x+1 (and 5x+1 with 5 in place of 3), the starts y produced by the modular
    test at (d, i) are exactly the depth-(d-1) preimages of the off-ray preimage q_i of X_i, and
    there are none when q_i does not exist.
Run: python3 -I structure.py
"""

from __future__ import annotations


def step(x: int, a: int) -> int:
    return x // 2 if x % 2 == 0 else (a * x + 1) // 2


def run(x: int, d: int, a: int) -> tuple[int, int]:
    j = 0
    for _ in range(d):
        if x % 2:
            j += 1
        x = step(x, a)
    return x, j


def preimages(x: int, a: int) -> list[int]:
    out = [2 * x]
    if (2 * x - 1) % a == 0 and (2 * x - 1) // a % 2 == 1 and (2 * x - 1) // a > 0:
        out.append((2 * x - 1) // a)
    return out


def level(q: int, e: int, a: int) -> set[int]:
    cur = {q}
    for _ in range(e):
        cur = {p for x in cur for p in preimages(x, a)}
    return cur


def offray(xprev: int, xi: int, a: int) -> int | None:
    for p in preimages(xi, a):
        if p != xprev:
            return p
    return None


def check_c1(dmax: int, a: int) -> None:
    worst = 0.0
    for d in range(1, dmax + 1):
        for r in range(2**d):
            t, j = run(r, d, a)
            assert t < a**j or (r == 0 and t == 0), (d, r, t, j)
            if a**j > 0:
                worst = max(worst, t / a**j)
    print(f"C1 a={a}: T^d r < a^J for all r<2^d, d<={dmax}; max ratio {worst:.6f}")


def check_c2(m: int, length: int, dmax: int, a: int) -> None:
    xs = [m]
    for _ in range(length):
        xs.append(step(xs[-1], a))
    assert len(set(xs)) == len(xs), "segment not injective"
    cnt = 0
    for i in range(1, length + 1):
        q = offray(xs[i - 1], xs[i], a)
        for d in range(1, dmax + 1):
            test = set()
            for r in range(2**d):
                t, j = run(r, d, a)
                if t != xs[i] % a**j:
                    continue
                tp, _ = run(r, d - 1, a)
                if tp % 2 == xs[i - 1] % 2:
                    continue
                test.add(r + 2**d * (xs[i] // a**j))
            want = set() if q is None else level(q, d - 1, a)
            assert test == want, (m, i, d, sorted(test)[:5], sorted(want)[:5])
            # first contact really at clock d and target index i
            for y in test:
                orb = [y]
                for _ in range(d):
                    orb.append(step(orb[-1], a))
                assert orb[d] == xs[i] and not set(orb[:d]) & set(xs)
            cnt += 1
    print(f"C2 a={a} m={m}: modular test == T^-(d-1)(q_i) at {cnt} pairs (i<={length}, d<={dmax})")


if __name__ == "__main__":
    check_c1(18, 3)
    check_c1(16, 5)
    check_c2(27, 60, 12, 3)
    check_c2(2**20 - 1, 40, 11, 3)
    check_c2(7, 40, 11, 5)
