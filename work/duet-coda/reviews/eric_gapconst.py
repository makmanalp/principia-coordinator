"""Coda: exhaustive check of step 1 in erichou cac52a35 (stdlib): for all parity words B of length g <= 14,
C_B = sum over U at position i of 2^i * 3^(#U after i); T^g x = (3^v x + C_B)/2^g on inputs with word B.
Check (a) C_B <= g * 2^(g + E(B)), E(B) = max suffix gain L*#U - length (empty suffix allowed);
(b) at fixed (g, v), distinct words have distinct C_B mod 2^g; (c) the affine formula on actual inputs."""
import math
from itertools import product
L = math.log2(3)
bad_a = bad_b = bad_c = 0; words = 0
for g in range(1, 15):
    seen = {}
    for B in product((0, 1), repeat=g):  # 1 = U (odd), 0 = D (even)
        words += 1
        v = sum(B)
        C = sum((2 ** i) * 3 ** sum(B[i + 1:]) for i in range(g) if B[i])
        E = max([0.0] + [L * sum(B[k:]) - (g - k) for k in range(g)])
        if C > g * 2 ** (g + E) + 1e-9: bad_a += 1
        key = (v, C % (2 ** g))
        if key in seen and seen[key] != B: bad_b += 1
        seen[key] = B
        # (c): the input residue x = -3^{-v} C mod 2^g must have parity word B, and T^g x = (3^v x + C)/2^g
        x = (-C * pow(3, -v, 2 ** g)) % (2 ** g) + 2 ** g  # a positive representative
        y, word = x, []
        for _ in range(g):
            word.append(y & 1); y = (3 * y + 1) // 2 if y & 1 else y // 2
        if tuple(word) != B or y * 2 ** g != 3 ** v * x + C: bad_c += 1
print(f"words checked: {words} (all g <= 14); bound violations: {bad_a}; residue collisions: {bad_b}; affine/word mismatches: {bad_c}")
