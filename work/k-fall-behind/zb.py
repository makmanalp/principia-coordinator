"""Zero-branch check for affine images of the 12/21 coding set K (exact 2-adic arithmetic mod 2^P).

K = odd 2-adic x whose itinerary under the odd map (3x+1)/2^v2 is a concatenation of a = 12, b = 21.
In parity-vector coordinates (shortcut map T(n) = n/2 or (3n+1)/2) a = 110, b = 101.
For H(x) = (N x + k) / 3^j with v = v2(N), the claim checked here:
  (1) the two children of every cylinder of K have companions H(x) whose parity vectors agree below
      level 3i+1+v and differ at it (H(K) keeps K's branching, shifted by v);
  (2) along the "zero branch" (take output bit 0 at every branching level) the output has at most
      2 ones in every aligned block of 3 levels, so the excess E = ones - 2(level - v)/3 never rises.
Usage: python3 -I zb.py [blocks]
"""

import sys

A_WORD = (1, 2)  # block a = letters 1,2
B_WORD = (2, 1)  # block b = letters 2,1


def point_mod(word: list[int], prec: int, tail: int = -7) -> int:
    """x = f_word(tail) mod 2^prec, f_e(z) = (2^e z - 1)/3, applied from the last letter backwards."""
    m = 1 << prec
    inv3 = pow(3, -1, m)
    z = tail % m
    for e in reversed(word):
        z = ((z << e) - 1) * inv3 % m
    return z


def parity_bits(y: int, nbits: int) -> list[int]:
    """First nbits of the parity vector of y (valid if y is known mod 2^nbits)."""
    out = []
    for _ in range(nbits):
        b = y & 1
        out.append(b)
        y = (3 * y + 1) >> 1 if b else y >> 1
    return out


def H_mod(x: int, N: int, k: int, j: int, prec: int) -> int:
    m = 1 << prec
    return (N * x + k) * pow(3, -j, m) % m


def letters(blocks: str) -> list[int]:
    w: list[int] = []
    for c in blocks:
        w.extend(A_WORD if c == "a" else B_WORD)
    return w


def zero_branch(
    N: int, k: int, j: int, nblocks: int, prefix: str = ""
) -> tuple[str, list[int], bool]:
    """Build the zero branch below cylinder `prefix`; return (blocks, output parity bits, branching ok)."""
    v = (N & -N).bit_length() - 1
    blocks = prefix
    ok = True
    for i in range(len(prefix), nblocks):
        lvl = 3 * i + 1 + v  # branching level of the output
        prec = 3 * (i + 1) + 1 + v + 4
        ys = []
        for c in "ab":
            x = point_mod(letters(blocks + c), prec)
            ys.append(parity_bits(H_mod(x, N, k, j, prec), lvl + 1))
        if ys[0][:lvl] != ys[1][:lvl] or ys[0][lvl] == ys[1][lvl]:
            ok = False
        blocks += "a" if ys[0][lvl] == 0 else "b"
    prec = 3 * nblocks + 1 + v + 4
    x = point_mod(letters(blocks), prec)
    bits = parity_bits(H_mod(x, N, k, j, prec), 3 * nblocks + v)
    return blocks, bits, ok


def block_ones(bits: list[int], v: int) -> list[int]:
    return [sum(bits[3 * i + v : 3 * i + v + 3]) for i in range((len(bits) - v) // 3)]


def main() -> None:
    nblocks = int(sys.argv[1]) if len(sys.argv) > 1 else 120
    maps = [
        (1, 0, 0),
        (4, 1, 1),
        (4, -1, 1),
        (8, -5, 2),
        (16, -29, 3),
        (2, 9, 0),
        (8, 37, 0),
        (4, 17, 1),
        (8, 31, 2),
        (5, 14, 1),
        (10, 25, 2),
        (7, 3, 0),
        (11, -2, 1),
        (13, 5, 2),
        (1, 2, 0),
    ]
    for N, k, j in maps:
        v = (N & -N).bit_length() - 1
        for prefix in ("", "aaaa", "abab", "bbba"):
            blocks, bits, ok = zero_branch(N, k, j, nblocks, prefix)
            bo = block_ones(bits, v)
            start = len(prefix)
            mx = max(bo[start:]) if bo[start:] else -1
            tail = "".join(map(str, bits[-12:]))
            excess_drop = sum(2 - c for c in bo[start:])
            print(
                f"H=({N}x{k:+d})/3^{j} v={v} prefix={prefix or '-':5s} branching_ok={ok} "
                f"max_ones_per_block={mx} total_drop={excess_drop} out_tail={tail} in_tail={blocks[-8:]}"
            )


if __name__ == "__main__":
    main()
