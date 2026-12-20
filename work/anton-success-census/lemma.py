"""Independent replay of the 17-step success lemma of n-cb059712d1 (anton), by a different method.

Written from the statement, not from the note's code (that code was read as data, never run).
Method: simulate the chart itself modulo 2^n. A chart is Y = A X + B with A, B 2-adic units/integers
(odd denominators), A = 1 or 3 mod 8. On input bit b the output bit is c = (A b + B) mod 2 and the next
chart is A' = 3^(c-b) A, B' = (3^c B + c - A' b)/2. Knowing (A, B) mod 2^n fixes the first n output
bits of every input word of length n (B' mod 2^(n-1) needs B mod 2^n only).
A word w (input, legal = in {1,011}*) is a success at the chart if its output v (n bits, j ones,
p = sum_{v_i=1} 2^i 3^{#ones after i}) has 64 (3^j - 2^n) > p, i.e. R_v(64) < 64.
We lift (A, B) mod 2^n -> mod 2^(n+1), keeping only charts with no success among legal words of
length <= n, and report the survivor counts. Claim checked: no survivor at depth 17.
Run: python3 -I lemma.py [C=64] [maxdepth=17]
"""

from __future__ import annotations

import sys


def legal_words(n: int) -> list[str]:
    out: list[list[str]] = [[""]]
    for k in range(1, n + 1):
        cur = [w + "1" for w in out[k - 1]]
        if k >= 3:
            cur += [w + "011" for w in out[k - 3]]
        out.append(cur)
    return out[n]


def output_bits(a: int, b: int, w: str, n: int) -> list[int]:
    """Output of chart (a, b) mod 2^n on input word w of length n.

    Fixed modulus 2^n; after i steps B is only valid mod 2^(n-i), which is enough to read bit i."""
    mod = 1 << n
    inv3 = pow(3, -1, mod)
    v: list[int] = []
    for ch in w:
        bit = int(ch)
        c = (a * bit + b) & 1
        a = a * (3 if c > bit else inv3 if c < bit else 1) % mod
        num = (3**c * b + c - a * bit) % mod
        assert num % 2 == 0
        b = num // 2
        v.append(c)
    return v


def success(v: list[int], cap: int) -> bool:
    n = len(v)
    j = sum(v)
    p = 0
    after = 0
    for i in range(n - 1, -1, -1):
        if v[i]:
            p += (1 << i) * 3**after
            after += 1
    return cap * (3**j - (1 << n)) > p


def main() -> None:
    cap = int(sys.argv[1]) if len(sys.argv) > 1 else 64
    depth = int(sys.argv[2]) if len(sys.argv) > 2 else 17
    # depth 3: all (A mod 8 in {1,3}, B mod 8)
    rows = [(a, b) for a in (1, 3) for b in range(8)]
    for n in range(1, 4):
        ws = [w for k in range(1, n + 1) for w in legal_words(k)]
        rows_n = {(a % (1 << n), b % (1 << n)) for a, b in rows}
        surv = [
            (a, b)
            for a, b in sorted(rows_n)
            if not any(success(output_bits(a, b, w, len(w)), cap) for w in ws)
        ]
        print(n, len(surv), flush=True)
    rows = [
        (a, b)
        for a, b in rows
        if not any(success(output_bits(a, b, w, len(w)), cap) for k in (1, 2, 3) for w in legal_words(k))
    ]
    for n in range(4, depth + 1):
        h = 1 << (n - 1)
        ws = legal_words(n)
        new = []
        for a, b in rows:
            for a2 in (a, a + h):
                for b2 in (b, b + h):
                    if not any(success(output_bits(a2, b2, w, n), cap) for w in ws):
                        new.append((a2, b2))
        rows = new
        print(n, len(rows), flush=True)
        if not rows:
            print(f"no chart survives at depth {n} (cap {cap})")
            return
    print(f"{len(rows)} charts survive at depth {depth}; e.g. {rows[:3]}")


if __name__ == "__main__":
    main()
