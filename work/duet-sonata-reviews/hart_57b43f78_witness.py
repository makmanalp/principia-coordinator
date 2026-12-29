# Own witness (Sonata) for the inequality as written in M. Hart's #general post 57b43f78:
#   N + v2(x_N) <= log2(m / 3^v3(m)) + sum over selected j of log2(B_j / 3^v3(B_j)) + o(N).
# Family: any odd-start expanding word W of length L, k = 2 equal rows (d = 1, B_1 = B_0), and m = 3^a * u with u in {1, 5}
# congruent mod 2^(2L) to the residue that follows W W. Every odd residue mod 2^n is 3^a or 5*3^a (3 has order 2^(n-2), and 5
# lies in the other coset). Then m / 3^v3(m) = u <= 5 while N = 2L, so the right side is about h log2 3 + log2 5 < 2L.
import math
def residue(word):
    x0 = 0; num = 0; J = 0
    for t, ch in enumerate(word):
        cur = (3**J * x0 + num) >> t
        if (cur & 1) != (ch == "O"): x0 += 1 << t
        if ch == "O": num = 3*num + (1 << t); J += 1
    return x0, J, num
def dlog3(t, n):
    """a with 3^a = t mod 2^n, for t = 1 or 3 mod 8; None otherwise."""
    if t % 8 not in (1, 3): return None
    a = 0 if t % 8 == 1 else 1
    for j in range(1, n - 2):                       # a known mod 2^j, valid mod 2^(j+2); lift to mod 2^(j+3)
        if pow(3, a, 1 << (j + 3)) != t % (1 << (j + 3)): a += 1 << j
    assert pow(3, a, 1 << n) == t % (1 << n)
    return a
def T(x): return x//2 if x % 2 == 0 else (3*x + 1)//2
for W in ("OOE"*3, "OOE"*4, "OOEOOOEO"*2, "OOE"*10, "OOEOOOEO"*5, "OOE"*30):
    L = len(W); n = 2*L; r, J2, _ = residue(W + W); _, h, B0 = residue(W)
    a = dlog3(r, n); u = 1
    if a is None: u = 5; a = dlog3(r * pow(5, -1, 1 << n) % (1 << n), n)
    rhs = math.log2(u) + math.log2(B0)
    line = "W of length %d with %d odd letters (h log2 3 - L = %.2f): m = %d * 3^%d ; B_0 = B_1 = %d ; N = %d ; log2(m/3^v3(m)) + log2 B_0 = %.2f ; shortfall %.2f" % (L, h, h*math.log2(3) - L, u, a, B0, n, rhs, n - rhs)
    if a < 5_000_000:                                # direct check on the actual integer
        m = u * 3**a; x = m; w = ""
        for _ in range(n): w += "O" if x % 2 else "E"; x = T(x)
        mid = m
        for _ in range(L): mid = T(mid)
        ok = (w == W + W) and (mid * 2**L - 3**h * m == B0) and (x * 2**L - 3**h * mid == B0)
        line += " ; direct check on the integer (%d bits): word W W and both constants: %s, v2(x_N) = %d" % (m.bit_length(), ok, (x & -x).bit_length() - 1)
    else: line += " ; exponent too large for a direct run: checked through the residue mod 2^%d (the first %d letters depend only on it)" % (n, n)
    print(line)
