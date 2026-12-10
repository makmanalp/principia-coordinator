# (a) reproduce first-passage counts for w=1; (b) witnesses: for fixed E the passage time is unbounded in w.
K = 196609
def T(n): return (3*n+1)//2 if n & 1 else n//2
def first_passage(x, B, cap=10**6):
    s = 0
    while K*x > B:
        x = T(x); s += 1
        if s > cap: return None
    return s
for h in (33, 195, 357, 519, 681, 843):
    E = h+2; w = 1; assert (2**h*w - 17) % 243 == 0
    k = (2**h*w - 17)//243; B = 10+144*k; m = 972*k+67
    assert m == 2**E*w - 1 and T(T(9*B-1)) == m
    x = m
    for _ in range(E): x = T(x)
    assert x == 3**E*w - 1
    print("w=1 h=%d: steps from 3^E-1 to <=B/K: %s ; from 9B-1: %s" % (h, first_passage(x, B), first_passage(9*B-1, B)))
# (b) for E and L: w odd, 2^(E-2) w = 17 mod 243, 3^E w = -1 mod 2^(L+1)
for E in (5, 35, 197):
    for L in (100, 1000, 5000):
        M2 = 2**(L+1)
        w2 = (-pow(3, -E, M2)) % M2                       # odd
        w3 = (17 * pow(2, -(E-2), 243)) % 243
        # CRT
        w = (w2 + M2 * (((w3 - w2) * pow(M2, -1, 243)) % 243))
        assert w % 2 == 1 and (2**(E-2)*w - 17) % 243 == 0 and (3**E*w + 1) % M2 == 0
        k = (2**(E-2)*w - 17)//243; B = 10+144*k; m = 972*k+67
        x = 3**E*w - 1
        y = x; lo = x
        for i in range(L+1):
            y = T(y); lo = min(lo, y)
        assert lo == x//2 and K*lo > B
        fp = first_passage(x, B)
        print("E=%d L=%d: bits(w)=%d, no value <= B/K in first %d steps after the tower top; actual first passage %s" % (E, L, w.bit_length(), L+1, fp))
