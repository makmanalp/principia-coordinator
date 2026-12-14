#!/usr/bin/env python3 -I
"""Dingus48: exact-integer recompute of the power-window family (kelvinleung n-9ac281247a). Stdlib only.
B(v) = A + S v.  Claims checked: forced 32-step sections of both arms as affine forms, the exponent
progression, the Mersenne reformulation, residues of B(v) that need no huge integer."""
A = 126768278387294290
S = 184884258895036416
A0 = 102914323942373318
A1 = 11434924882485926
K0 = 4660752673333329
PER = 2 * 3 ** 33

def T(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2

def forced(X, Y):
    """forced shortcut steps of the form X + Y t (t >= 0 integer): returns (X', Y', clock, word)."""
    c, w = 0, ""
    while Y % 2 == 0:
        if X % 2 == 0:
            X, Y, w = X // 2, Y // 2, w + "0"
        else:
            X, Y, w = (3 * X + 1) // 2, 3 * Y // 2, w + "1"
        c += 1
    return X, Y, c, w

assert S == 2 ** 32 * 3 ** 16
L = forced(A, S)
U = forced(9 * A - 1, 9 * S)
print("lower arm B:     T^%d = %d + 3^36 v  (odd steps %d) word %s" % (L[2], L[0], L[3].count("1"), L[3]))
print("upper arm 9B-1:  T^%d = %d + 3^34 v  (odd steps %d) word %s" % (U[2], U[0], U[3].count("1"), U[3]))
assert L[:3] == (A0, 3 ** 36, 32) and U[:3] == (A1, 3 ** 34, 32) and A0 == 9 * A1 - 16
# pointwise check with literal iteration
for v in (0, 1, 2, 33802, 10 ** 30 + 7):
    x, y = A + S * v, 9 * (A + S * v) - 1
    for _ in range(32):
        x, y = T(x), T(y)
    assert x == A0 + 3 ** 36 * v and y == A1 + 3 ** 34 * v
# exponent progression
M = 3 ** 34
assert pow(2, K0, M) == A1 and pow(2, PER, M) == 1 and pow(2, PER // 2, M) != 1 and pow(2, PER // 3, M) != 1
assert K0 % 2 == 1 and PER % 2 == 0
print("2^k = A1 mod 3^34 iff k = %d mod %d (ord of 2 mod 3^34 = 2*3^33); every such k is odd" % (K0, PER))
# Mersenne reformulation, symbolic in n = k: lower section 9*2^k-16; 4 halvings -> 9*2^(k-4)-1 = T^2(2^(k-2)-1)
for k in range(7, 60):
    low = 9 * 2 ** k - 16
    for _ in range(4):
        low = T(low)
    mer = 2 ** (k - 2) - 1
    assert low == T(T(mer)) == 9 * 2 ** (k - 4) - 1
    x = mer
    for _ in range(k - 2):
        x = T(x)
    assert x == 3 ** (k - 2) - 1
print("T^36(B(v_k)) = T^2(2^(k-2)-1) and T^(k-2)(2^(k-2)-1) = 3^(k-2)-1: checked symbolically for k = 7..59 in the section")
# small-k analogue of the family with a small modulus is in worlds.py; residues of the real family:
def Bmod(m, k):
    """B(v_k) mod m without building v_k (m coprime to 3 handled by inverse; general m by CRT on 3-part)."""
    # v = (2^k - A1)/3^34: compute modulo m*3^34 then divide
    num = (pow(2, k, m * M) - A1) % (m * M)
    assert num % M == 0
    return (A + S * (num // M)) % m
for q in range(3):
    k = K0 + PER * q
    print("q=%d: B mod 576 = %d, B mod 2304 = %d, B mod 9 = %d, v mod 2^16 = %d" % (
        q, Bmod(576, k), Bmod(2304, k), Bmod(9, k), ((pow(2, k, 2 ** 16 * M) - A1) % (2 ** 16 * M)) // M))
# ray 40 (B = 27023769890578 + 2^30*3^9 R) and the common forest ray (5889309568786 + 2^30*3^8 z)
for nm, a, s in (("ray 40", 27023769890578, 2 ** 30 * 3 ** 9), ("common ray40+neighbours", 5889309568786, 2 ** 30 * 3 ** 8),
                 ("line nine", 83382330748690, 190210142896128)):
    g = (A - a) % s
    print("%s: (A - a) mod s = %d; S mod s = %d -> %s" % (nm, g, S % s, "B(v) on it for every v, R(v) = %d + %d v" % ((A - a) // s, S // s) if g == 0 and S % s == 0 else "not a sub-progression"))
print("bits: A %d, S %d, A0 %d, A1 %d; k0 bits %d" % (A.bit_length(), S.bit_length(), A0.bit_length(), A1.bit_length(), K0.bit_length()))
