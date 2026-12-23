"""Rigorous integer-interval check: lo <= 3^e * 2^(P-L) <= hi, P fixed-point bits."""
import sys
P = 400
def bounds(e: int, L: int) -> tuple[int, int]:
    # binary exponentiation of 3 with exact integers truncated to keep ~P+64 bits; track exponent shift
    lo, hi, sh = 1, 1, 0   # lo*2^sh <= 3^m <= hi*2^sh
    for bit in bin(e)[2:]:
        lo, hi, sh = lo*lo, hi*hi, 2*sh
        if bit == '1':
            lo, hi = 3*lo, 3*hi
        k = max(0, hi.bit_length() - (P + 64))
        if k:
            lo >>= k; hi = -((-hi) >> k); sh += k
    # value 3^e / 2^L scaled by 2^P: lo*2^(sh+P-L)
    s = sh + P - L
    if s >= 0:
        return lo << s, hi << s
    return lo >> -s, -((-hi) >> -s)
for e, L in [(397573379, 630138897), (6189245291, 9809721694), (6586818670, 10439860591)]:
    lo, hi = bounds(e, L)
    one = 1 << P
    epsden = 100 * 18**5
    # delta = val - 1, report rigorous interval
    dlo, dhi = (lo - one) / one, (hi - one) / one
    neg_ok = hi < one and (one - lo) * epsden * 18 <= one      # 1 - eps/18 <= val < 1
    pos_ok = lo > one and (hi - one) * epsden * 9 <= one      # 1 < val <= 1 + eps/9
    print(e, L, "delta in [%.6e, %.6e]" % (dlo, dhi), "neg-case ok" if neg_ok else "", "pos-case ok" if pos_ok else "")
