"""Exact census of lower-clock competitors at a trit extension (anton, n-df8e4fdec7).

Written from the statement of the note, stdlib only. World 3x+d (d = 1 is Collatz).

Objects (for positive odd x, horizon i, tail r):
  S       odd-to-odd map of 3x+d, gap f = number of halvings (= shortcut T-steps).
  m_i(y)  E_i(y) + floor(log2 S^i y), E_i = total gap of the first i odd steps.
  z       trit direction mod 3^r: x + d + 2^m z = 0 mod 3^r  (m = m_i(x)).
  competitor y: positive odd, m_i(y) = m - D with D > 0, and some inverse word of r gaps
          (u -> (2^f u - d)/3), total F, legal at y + 2^(m-D) z modulo 3^r, with
          2^(m-D+F) < 3^(i+r).
The note's dissection of a word: v = word^-1(y) (rational), t = F - D,
  w = v - 2^t (x+d)/3^r (claimed odd integer), n = T^t w, j = odd departures in the last D
  T-steps, T^t v = n + (x+d)/3^j.
"""

from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from typing import NamedTuple


def odd_step(y: int, d: int) -> tuple[int, int]:
    t = 3 * y + d
    f = (t & -t).bit_length() - 1
    return t >> f, f


def m_and_price(y: int, i: int, d: int) -> tuple[int, Fraction]:
    """(m_i(y), P_i(y)) with P_i(y) = 2^E V / 3^i."""
    v, e = y, 0
    for _ in range(i):
        v, f = odd_step(v, d)
        e += f
    return e + v.bit_length() - 1, Fraction(v << e, 3**i)


def t_step(u: Fraction, d: int) -> Fraction:
    """Shortcut map on odd-denominator rationals: parity is the numerator's parity."""
    if u.numerator % 2:
        return (3 * u + d) / 2
    return u / 2


def t_int(u: int, d: int) -> int:
    return (3 * u + d) // 2 if u % 2 else u // 2


def ceil_log2(c: Fraction) -> int:
    """Least B with 2^B >= c (c > 0)."""
    b = 0
    while Fraction(2**b) < c:
        b += 1
    while b > 0 and Fraction(2 ** (b - 1)) >= c:
        b -= 1
    return b


def cycle_points(bound: int, d: int, maxlen: int = 2000) -> dict[int, int]:
    """Integer periodic points n of T_d with |n| < bound, mapped to their cycle minimum."""
    out: dict[int, int] = {}
    for n in range(-bound + 1, bound):
        if n in out or n == 0 and d == 0:
            continue
        u, seen = n, [n]
        for _ in range(maxlen):
            u = t_int(u, d)
            if u == n:
                cyc = seen
                rep = min(cyc, key=abs)
                for c in cyc:
                    if abs(c) < bound:
                        out[c] = rep
                break
            seen.append(u)
    return out


def is_periodic(n: int, d: int, maxlen: int = 2000) -> bool:
    u = n
    for _ in range(maxlen):
        u = t_int(u, d)
        if u == n:
            return True
    return False


@lru_cache(maxsize=100000)
def cycle_rep(n: int, d: int, maxlen: int = 2000) -> int | None:
    """Representative (min |.|) of the cycle through n, or None if n is not periodic."""
    u, seen = n, [n]
    for _ in range(maxlen):
        u = t_int(u, d)
        if u == n:
            return min(seen, key=abs)
        seen.append(u)
    return None


def fmax(m2: int, i: int, r: int) -> int:
    """Largest F with 2^(m2+F) < 3^(i+r)."""
    return (3 ** (i + r)).bit_length() - 1 - m2


def legal_words(y0: int, r: int, fcap: int, d: int, limit: int = 200000) -> list[tuple[int, ...]]:
    """All words (f_1..f_r), f_k >= 1, total <= fcap, legal at y0 mod 3^r (inverse order)."""
    out: list[tuple[int, ...]] = []
    word: list[int] = []

    def rec(k: int, u: int, used: int) -> None:
        if len(out) >= limit:
            return
        if k == r:
            out.append(tuple(word))
            return
        rem = r - k
        mod_next = 3 ** (rem - 1)
        if u % 3 == 0 and d % 3 != 0:
            return
        f = 1
        # need 2^f u = d mod 3
        while (pow(2, f, 3) * u - d) % 3:
            f += 1
            if f > 2:
                return
        while used + f + (rem - 1) <= fcap:
            u2 = ((u << f) - d) // 3 % mod_next if mod_next > 1 else 0
            word.append(f)
            rec(k + 1, u2, used + f)
            word.pop()
            f += 2

    rec(0, y0 % 3**r, 0)
    return out


class Dissection(NamedTuple):
    F: int
    t: int
    j: int
    w: int
    n: int
    rep: int | None  # cycle representative of n, None if n not periodic
    parity_ok: bool  # first t parities of w equal the word's, and T^t v = n + (x+d)/3^j


def dissect(word: tuple[int, ...], y: int, x: int, D: int, r: int, d: int) -> Dissection:
    """Integer-only dissection. N = 3^r v is built by N_k = 2^f N_(k-1) - 3^(k-1) d."""
    N = y
    for k, f in enumerate(word):
        N = (N << f) - d * 3**k
    bits: list[int] = []
    for f in reversed(word):
        bits.append(1)
        bits.extend([0] * (f - 1))
    F = len(bits)
    t = F - D
    if t < 0:
        return Dissection(F, t, 0, 0, 0, None, False)
    j = sum(bits[t:])
    num = N - (x + d) * (1 << t)
    q, rem = divmod(num, 3**r)
    if rem or q % 2 == 0:
        return Dissection(F, t, j, 0, 0, None, False)
    w = q
    ok = True
    a = w
    for k in range(t):
        if a % 2 != bits[k]:
            ok = False
        a = t_int(a, d)
    n = a
    # T^t v = n + (x+d)/3^j is the shift identity; we follow the last D bits from it:
    U, sc = 3**j * n + (x + d), 3**j  # u = U / sc
    for k in range(t, F):
        if U % 2 != bits[k]:
            ok = False
        U = (3 * U + d * sc) // 2 if U % 2 else U // 2
    if U != y * sc:
        ok = False
    return Dissection(F, t, j, w, n, cycle_rep(n, d), ok)


class Comp(NamedTuple):
    y: int
    D: int
    words: int
    diss: list[Dissection]


@lru_cache(maxsize=4096)
def ylist(i: int, m2: int, ymax: int, d: int) -> tuple[int, ...]:
    """Positive odd y <= ymax with m_i(y) = m2."""
    return tuple(y for y in range(1, ymax + 1, 2) if m_and_price(y, i, d)[0] == m2)


def competitors(
    x: int, i: int, r: int, d: int = 1, dmax: int | None = None, limit: int = 200000, fcap_extra: int | None = None
) -> tuple[int, int, list[Comp]]:
    """Brute force from the definition. Returns (m, B, competitors)."""
    m, p = m_and_price(x, i, d)
    c = max(Fraction(1), p)
    B = ceil_log2(2 * c)
    M = 3**r
    z = (-(x + d) * pow(2, -m, M)) % M
    out: list[Comp] = []
    top = dmax if dmax is not None else B + 3
    for D in range(1, top + 1):
        m2 = m - D
        if m2 < 0:
            break
        # y bound: y <= P_i(y) * prod(1 + d/(3V))^-1 ; 3^i P_i(y) < 2^(m2+1)
        if d > 0:
            ymax = (1 << (m2 + 1)) // 3**i + 1
        else:
            ymax = (1 << (m2 + 1)) >> i if m2 + 1 >= i else 1
            ymax += 1
        fc = fmax(m2, i, r)
        if fcap_extra is not None:
            fc = min(fc, r + fcap_extra + D)
        if fc < r:
            continue
        for y in ylist(i, m2, ymax, d):
            ws = legal_words(y + (z << m2), r, fc, d, limit)
            if not ws:
                continue
            out.append(Comp(y, D, len(ws), [dissect(w, y, x, D, r, d) for w in ws]))
    return m, B, out


class Cand(NamedTuple):
    y: int
    D: int
    j: int
    n: int
    mok: bool  # m_i(y) = m - D


def candidates(x: int, i: int, d: int = 1, B: int | None = None, require_j: bool = True, shift: int | None = None) -> list[Cand]:
    """The note's list: 1 <= D <= B, 0 <= j <= D, n on a cycle with sign(n) = -sign(d)
    (negative cycles for d > 0), |n| < 2^(B+1-j), T^D(n + (x+d)/3^j) with exactly j odd
    departures is a positive odd integer y. `shift` replaces x+d (negative control)."""
    m, p = m_and_price(x, i, d)
    if B is None:
        B = ceil_log2(2 * max(Fraction(1), p))
    num = x + d if shift is None else shift
    cyc = cycle_points(2 ** (B + 1), d)
    out: list[Cand] = []
    for n in sorted(cyc):
        if n * d >= 0:
            continue
        for D in range(1, B + 1):
            for j in range(0, D + 1):
                if abs(n) >= 2 ** (B + 1 - j):
                    continue
                u = n + Fraction(num, 3**j)
                ones = 0
                for _ in range(D):
                    if u.numerator % 2:
                        ones += 1
                    u = t_step(u, d)
                if require_j and ones != j:
                    continue
                if u.denominator != 1 or u <= 0 or u.numerator % 2 == 0:
                    continue
                y = u.numerator
                out.append(Cand(y, D, j, n, m_and_price(y, i, d)[0] == m - D))
    return out


def reduced_list(x: int, i: int, d: int = 1, B: int | None = None) -> list[tuple[int, int, int]]:
    """The note's n = -1 list: y = S^j((x+1)/3^j - 1), D = E_j, 1 <= j <= B, D <= B, m test.
    Returns (y, D, j) passing m_i(y) = m - D.  (d = 1 only.)"""
    m, p = m_and_price(x, i, d)
    if B is None:
        B = ceil_log2(2 * max(Fraction(1), p))
    out = []
    for j in range(1, B + 1):
        u = Fraction(x + 1, 3**j) - 1
        ones = steps = 0
        dead = False
        while ones < j or u.numerator % 2 == 0:
            if u == 0:
                dead = True
                break
            if u.numerator % 2:
                ones += 1
            u = t_step(u, d)
            steps += 1
            if steps > 4 * B + 10:
                dead = True
                break
        if dead or steps > B or u.denominator != 1 or u <= 0:
            continue
        y = u.numerator
        if m_and_price(y, i, d)[0] == m - steps:
            out.append((y, steps, j))
    return out


def converse_witness(c: Cand, x: int, i: int, r: int, d: int = 1) -> tuple[bool, int, int] | None:
    """Build the converse word: back around the cycle of n until r-j odd points, then the D
    tail bits. Check legality at y + 2^(m-D) z mod 3^r directly, and the price.
    Returns (legal, F, price exponent slack bitlen(3^(i+r)) - 1 - (m-D+F)) or None."""
    m, _ = m_and_price(x, i, d)
    cyc = [c.n]
    u = t_int(c.n, d)
    while u != c.n:
        cyc.append(u)
        u = t_int(u, d)
    L = len(cyc)
    need = r - c.j
    if need <= 0:
        return None
    pos, cnt, t = 0, 0, 0
    while True:
        pos = (pos - 1) % L
        t += 1
        if cyc[pos] % 2:
            cnt += 1
            if cnt == need:
                break
    bits: list[int] = []
    p = pos
    for _ in range(t):
        bits.append(cyc[p] % 2)
        p = (p + 1) % L
    uq = c.n + Fraction(x + d, 3**c.j)
    for _ in range(c.D):
        bits.append(uq.numerator % 2)
        uq = t_step(uq, d)
    if bits[0] != 1:
        return None
    gaps: list[int] = []
    for b in bits:
        if b:
            gaps.append(1)
        else:
            gaps[-1] += 1
    word = list(reversed(gaps))  # inverse order from y
    M = 3**r
    z = (-(x + d) * pow(2, -m, M)) % M
    m2 = m - c.D
    a = (c.y + (z << m2)) % M
    legal = True
    for k, f in enumerate(word):
        if ((a << f) - d) % 3:
            legal = False
            break
        a = ((a << f) - d) // 3 % (3 ** (r - k - 1)) if r - k - 1 > 0 else 0
    F = len(bits)
    slack = fmax(m2, i, r) - F
    return legal and len(word) == r, F, slack
