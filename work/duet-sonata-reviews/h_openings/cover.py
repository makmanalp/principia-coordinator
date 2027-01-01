# Item 4 (Sonata): which MixedShortcutCandidate n < 2^22 are H openings, and which of those have a cheaper visitor to some Y_l (l <= 3)
# within the clock cap (bitmap has.bin from hopen.c, CAP = 160).  The candidate predicate is re-implemented from the Lean definitions.
def T(x): return (3*x + 1)//2 if x & 1 else x//2
def short_descent(r, K=12):
    x, s = r, 1
    for j in range(K + 1):
        if 0 < x < r and s <= (1 << j): return True
        if x & 1: s *= 3
        x = T(x)
    return False
extra = [(6,5,1,15,7),(4,10,81,1275,1007),(5,11,81,2247,1775),(0,9,729,433,303),(0,9,729,604,423),(6,12,81,303,239),(1,10,729,273,191),(4,13,729,6891,4839),(4,13,729,8907,6255),(4,13,729,10251,7199),(0,11,2187,325,303),(0,11,2187,919,859),(0,11,2187,991,927),(0,11,2187,1000,935),(0,11,2187,1090,1019),(0,11,2187,1171,1095),(0,11,2187,2170,2031),(1,12,2187,111,103),(1,12,2187,1213,1135),(1,12,2187,1623,1519)]
mods = [((1 << a) * f, res) for a, _, f, res, _ in extra]
nodesc = [not short_descent(r) for r in range(4096)]
def cand(n):
    return (n % 16 in (7, 11, 15) and nodesc[n % 4096] and n % 9 in (0, 1, 3, 6, 7) and n % 81 != 10 and n % 729 != 592
            and n % 2187 not in (205, 273) and not any(n % m == res for m, res in mods))
has = open("has.bin", "rb").read()
LIM = 1 << 22
tot = by16 = {7: 0, 11: 0, 15: 0}
tot = 0; H = 0; H1 = 0; H0 = 0; cov = 0; cov1 = 0; cov0 = 0; left = []
for n in range(2, LIM):
    if not cand(n): continue
    tot += 1; by16[n % 16] += 1
    if n % 8 == 3:
        H += 1
        if n % 3 == 1:
            H1 += 1; cov1 += has[n]
            if not has[n] and len(left) < 12: left.append(n)
        else: H0 += 1; cov0 += has[n]
        cov += has[n]
print("candidates below 2^22: %d ; by n mod 16: %s" % (tot, by16))
print("H openings among them (n = 3 mod 8, i.e. n = 11 mod 16): %d = %.4f of candidates" % (H, H/tot))
print("  with n = 1 mod 3: %d, of which a cheaper visitor to some Y_l (l <= 3, clock <= 160) exists: %d (%.4f)" % (H1, cov1, cov1/H1))
print("  with 3 | n:       %d, of which such a visitor exists: %d (%.4f)" % (H0, cov0, cov0/max(H0, 1)))
print("  smallest H-opening candidates with n = 1 mod 3 and no such visitor:", left)
# 3x-1 control: N(x) = x/2 or (3x-1)/2; H opening there is m = 5 mod 8 (m - 5 = 8^l u), Y = 9^l u + 5
def N(x): return (3*x - 1)//2 if x & 1 else x//2
for m in (5, 17, 37):
    par = []; y = m
    for _ in range(3): par.append(y & 1); y = N(y)
    print("control 3x-1: m = %d: first three parities %s, m mod 8 = %d, (m - 5)/8 = %s" % (m, par, m % 8, (m - 5)/8))
def visits(w, target, cap=200):
    for _ in range(cap):
        if w == target: return True
        w = N(w)
    return w == target
for m, l in ((5, 1), (37, 1)):
    u = (m - 5)//8**l; Y = 9**l*u + 5
    print("control 3x-1: m = %d (u = %d): Y = %d ; cheaper visitors w < m: %s" % (m, u, Y, [w for w in range(1, m) if visits(w, Y)]))
