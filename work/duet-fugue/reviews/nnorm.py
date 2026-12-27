"""N_G(g) = M_{2,1,2,2}(C_g)^{1/8} on G = Z/n (n = 2, 4), exact via integers. Returns ceil(1024*log2 N(g)) for
g given as integers over denominator 2^16 (the n-e870420755 s2 norm, as used in fa4104d8)."""
from itertools import product

def corr(F, n):
    # F: dict on (Z/n)^2 -> int ; R_F(v) = sum_x F(x) F(x+v)
    keys = list(product(range(n), repeat=2))
    return {v: sum(F[x] * F[((x[0] + v[0]) % n, (x[1] + v[1]) % n)] for x in keys) for v in keys}

def P_of(G, n):
    keys = list(product(range(n), repeat=2))
    C = {}
    for z, w in keys:
        s = sum(G[x] * G[(x + z) % n] * G[(x + w) % n] * G[(x + z + w) % n] for x in range(n))
        C[(z, w)] = s * s
    X = {k: v * v for k, v in corr(C, n).items()}
    Y = corr(X, n)
    Z = {k: v * v for k, v in corr(Y, n).items()}
    W = {k: v * v for k, v in corr(Z, n).items()}
    return sum(W.values())

def ceil_log1024(Gint, n):
    """Gint: integer entries = g * 2^16. Returns ceil(1024 log2 N(g))."""
    P = P_of(Gint, n)
    if P == 0:
        return None
    k = P.bit_length()
    if P == 1 << (k - 1):
        k -= 1
    return k - 16 * 1024

def mesh(j):  # 2^{-j/8} rounded up to a multiple of 2^-16, as an integer numerator
    # smallest integer a with a/2^16 >= 2^{-j/8}  <=>  a^8 >= 2^{128 - j}
    a = int(round(2 ** (16 - j / 8))) - 2
    while a ** 8 < (1 << (128 - j)):
        a += 1
    return a

if __name__ == "__main__":
    one = 1 << 16
    print("all-ones Z/4:", ceil_log1024([one] * 4, 4), "-> /4 =", -(-ceil_log1024([one] * 4, 4) // 4))
    print("all-ones Z/2:", ceil_log1024([one] * 2, 2))
    print("point Z/4:", ceil_log1024([one, 0, 0, 0], 4))
