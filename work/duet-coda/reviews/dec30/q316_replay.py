"""Coda's independent replay of erichou a83632d1 (q = 316), written from the message's text, not from its code.
Words: letters b_i = 19 + 4 d_i, first four forced (23,19,19,19); interval test w' = (27 w - 11 d)/16 in [0,1]
from w0 = 63/128 (as in 4607b238), through 55 blocks, using exact Fractions.
Residue: 16 Y_{i+1} = 27 Y_i + b_i, so 2^220 Y_55 = 27^55 Y_0 + C with C = sum 27^(54-i) 16^i b_i; Y_55 odd fixes
Y_0 mod 2^221 (forward composition). Then m = (32 Y_0 + 61) 3^-2217 mod 2^226. Check the least positive m
drops below itself within j shortcuts with 3^f < 2^j (f odd steps), which transfers to every lift m + h 2^226."""
from fractions import Fraction as F
NB = 55
layer = [(F(63, 128), ())]
for i in range(NB):
    nxt = []
    for w, word in layer:
        for d in (0, 1):
            if i < 4 and d != (1 if i == 0 else 0):
                continue
            w2 = (27 * w - 11 * d) / 16
            if 0 <= w2 <= 1:
                nxt.append((w2, word + (19 + 4 * d,)))
    layer = nxt
print("words after 55 blocks:", len(layer))
M220, M226 = 1 << 220, 1 << 226
i27 = pow(27 ** NB, -1, 1 << 221)
inv3 = pow(3, -2217, M226)
worst = 0; bad = 0; low22 = set()
for _, word in layer:
    C = sum(27 ** (NB - 1 - i) * 16 ** i * b for i, b in enumerate(word))
    y = (-C * i27) % M220                       # Y_0 mod 2^220
    for k in (0, 1):                            # fix bit 220 so that Y_55 is odd
        Y0 = y + k * M220
        q, r = divmod(27 ** NB * Y0 + C, M220)
        if r == 0 and q % 2 == 1:
            break
    else:
        raise SystemExit("no odd Y_55")
    m = (32 * Y0 + 61) * inv3 % M226
    low22.add(m % (1 << 22))
    z, f = m, 0
    for j in range(1, 227):
        if z & 1:
            f += 1; z = (3 * z + 1) // 2
        else:
            z //= 2
        if z < m:
            break
    if not (z < m and 3 ** f < 2 ** j):
        bad += 1
    worst = max(worst, j)
print("all m mod 2^22:", sorted(low22))
print("residues failing the drop-with-3^f<2^j test:", bad, "; largest drop time:", worst)
