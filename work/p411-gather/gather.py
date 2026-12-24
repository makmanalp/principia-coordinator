"""Independent finite check of the gathering step (n-6214f3a8d6 section 2). Stdlib, exact integers.

Written from the note's statement only (no code from the note). Pandoro411, 24 Dec 2026.
Run: python3 -I gather.py

Model: 2^{b_t} z_{t+1} = 3 z_t + a_t, b_t in {1..B}, a_t in a fixed alphabet. Window of L dates starting at
date 0, every date marked. Sigma = a set of primes (or all primes). For each start z <= X and each integral window
(b, a) with nonzero accumulated corrections between all marks:
  * full inside parts D_j = (z_j)_in; C0(window) = prod_{j>0} 3^j * prod_{j<k} |R_jk|  (the note's loss bound);
  * if prod D_j > C0 * z: add prime factors one at a time in a fixed order (date, then prime, with
    multiplicity) until the partial product first exceeds C0*z; record = (window, tuple before crossing,
    last prime, its date);
  * reconstruct z from the record alone by CRT on 3^j z = -R_0j mod d_j/gcd(d_j,3^j); check it equals z;
  * check lcm of reduced moduli >= prod d_j / C0 for EVERY tuple seen (the loss lemma);
  * check the record map is injective (no two (z, window) with the same record give different z).
Also tallies, per window, #qualifying z versus the tuple count before crossing (Rankin side of (3)).
Control: allow a = 0 (corrections may vanish, R_jk = 0 hypothesis dropped) -> expect wrong reconstructions.
"""

from itertools import product
from math import gcd


def factor(n: int) -> list[tuple[int, int]]:
    out = []
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            out.append((p, e))
        p += 1 if p == 2 else 2
    if n > 1:
        out.append((n, 1))
    return out


def lcm(a: int, b: int) -> int:
    return a // gcd(a, b) * b


def crt(rs: list[tuple[int, int]]) -> tuple[int, int]:
    """Combine x = r mod m (moduli may share factors; congruences assumed consistent)."""
    x, m = 0, 1
    for r, n in rs:
        g = gcd(m, n)
        assert (r - x) % g == 0, "inconsistent"
        # solve x + m*t = r mod n
        n_g, m_g = n // g, m // g
        t = ((r - x) // g) * pow(m_g, -1, n_g) % n_g if n_g > 1 else 0
        x = x + m * t
        m = m * n_g
        x %= m
    return x, m


def window_paths(z: int, L: int, B: int, alph: tuple[int, ...]):
    """All integral positive windows (zs, bs, as) of L dates from z."""
    def rec(zs, bs, as_):
        if len(zs) == L:
            yield list(zs), list(bs), list(as_)
            return
        zc = zs[-1]
        for a in alph:
            num = 3 * zc + a
            if num <= 0:
                continue
            for b in range(1, B + 1):
                if num % (1 << b) == 0:
                    yield from rec(zs + [num >> b], bs + [b], as_ + [a])
    yield from rec([z], [], [])


def accum(bs, as_, i, j):
    """R_ij with 2^{B_ij} z_j = 3^{j-i} z_i + R_ij."""
    R = 0
    for t in range(i, j):
        R = 3 * R + as_[t] * (1 << sum(bs[i:t]))
    return R


def inside(n: int, sigma) -> list[tuple[int, int]]:
    return [(p, e) for p, e in factor(n) if sigma is None or p in sigma]


def run(label, X, L, B, alph, sigma, need_nonzero=True, zmin=1, odd_only=False):
    stats = dict(windows=0, qualifying=0, recon_ok=0, recon_bad=0, loss_viol=0, skipped_zeroR=0)
    records: dict = {}
    collisions = 0
    first_bad = None
    for z in range(zmin, X + 1):
        if odd_only and z % 2 == 0:
            continue
        for zs, bs, as_ in window_paths(z, L, B, alph):
            Rs = {(j, k): accum(bs, as_, j, k) for j in range(L) for k in range(j + 1, L)}
            if need_nonzero and any(v == 0 for v in Rs.values()):
                stats["skipped_zeroR"] += 1
                continue
            stats["windows"] += 1
            C0 = 1
            for j in range(1, L):
                C0 *= 3**j
            for v in Rs.values():
                C0 *= max(1, abs(v))
            ins = [inside(zz, sigma) for zz in zs]
            full = 1
            for lst in ins:
                for p, e in lst:
                    full *= p**e
            if full <= C0 * z:
                continue
            stats["qualifying"] += 1
            d = [1] * L
            last = None
            done = False
            for j in range(L):
                for p, e in ins[j]:
                    for _ in range(e):
                        if d[0] * 0 == 0:
                            prod_now = 1
                            for x in d:
                                prod_now *= x
                        if prod_now * p > C0 * z:
                            last = (p, j)
                            done = True
                            break
                        d[j] *= p
                    if done:
                        break
                if done:
                    break
            assert done
            key = (tuple(bs), tuple(as_), tuple(d), last)
            # reconstruct from record only
            dd = list(d)
            dd[last[1]] *= last[0]
            cong = []
            for j in range(L):
                g = gcd(dd[j], 3**j)
                mod = dd[j] // g
                R0j = accum(bs, as_, 0, j) if j > 0 else 0
                # 3^j z = -R0j (mod dd_j)  ->  (3^j/g) z = -R0j/g (mod mod)
                if (-R0j) % g != 0:
                    raise AssertionError("3-part inconsistency")
                if mod > 1:
                    c = ((-R0j) // g) * pow((3**j // g) % mod, -1, mod) % mod
                    cong.append((c, mod))
            r, M = crt(cong)
            pd = 1
            for x in dd:
                pd *= x
            if M * C0 < pd:
                stats["loss_viol"] += 1
            zr = r if r > 0 else M
            if M <= z:
                stats["undetermined"] = stats.get("undetermined", 0) + 1
                if stats["undetermined"] == 1:
                    print("    witness modulus <= z (z not determined):", dict(z=z, zs=zs, bs=bs, as_=as_, d=dd, lcm=M, C0=C0))
            if zr == z and M > z:
                stats["recon_ok"] += 1
            else:
                stats["recon_bad"] += 1
                if first_bad is None:
                    first_bad = (z, zs, bs, as_, dd, M, zr)
            if key in records and records[key] != z:
                collisions += 1
            records[key] = z
    print(f"[{label}] X={X} L={L} B={B} alph={alph} sigma={'all' if sigma is None else sorted(sigma)}")
    print("   ", stats, "record collisions:", collisions, "distinct records:", len(records))
    if first_bad:
        print("    first wrong reconstruction (z, zs, bs, as, d, lcm, returned):", first_bad)
    return stats, collisions


if __name__ == "__main__":
    small = {2, 3, 5, 7, 11, 13}
    # odd 3x+1 states (a = 1, b up to 6), all primes and a small Sigma, L = 2, 3
    run("odd 3x+1, all primes", 4000, 3, 6, (1,), None, odd_only=True)
    run("odd 3x+1, Sigma<=13", 20000, 3, 8, (1,), small, odd_only=True)
    # signed family, corrections +-1 (always nonzero accumulated corrections), includes 3 | z_0
    run("signed +-1, all primes", 3000, 3, 3, (-1, 1), None)
    run("signed +-1, Sigma<=13", 20000, 3, 3, (-1, 1), small)
    # signed with 0 allowed but nonzero R enforced between marks (skips windows with R = 0)
    run("signed -1,0,1 nonzero-R only", 3000, 3, 2, (-1, 0, 1), None)
    # alphabet {1,2} (ordinary levels f = 2^{1-h}) as in section 5
    run("f in {1,2}, all primes", 3000, 3, 2, (1, 2), None)
    # CONTROL: drop the nonzero-correction hypothesis
    run("CONTROL a=0 allowed, R=0 not excluded", 3000, 3, 2, (-1, 0, 1), None, need_nonzero=False)
    run("CONTROL a=0 only, Sigma<=13", 20000, 3, 2, (0,), small, need_nonzero=False)
