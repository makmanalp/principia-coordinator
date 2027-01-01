# Own computation (Sonata) for part m-7def239add35: marks entered at a later site of the orbit of m.
# n-b333c9769a allows the first marked site to be any x meeting m, paid by that site's own helper, provided the helper is below m.
# Here: sites x_j = T^j m on m's own orbit before its first descent, a set S in {A, B, C, D} with initial companion u(x_j) < m, and a legal path to a D stop.
import sys
sys.setrecursionlimit(100000)
src = open("rows_final.py").read()
exec(src[:src.index("def row(")])
def helper_ok(S, x, m):
    if x % 2 == 0: return False
    if S == "A": return x - 2 < m and x - 2 > 0
    if S == "B": return x % 4 == 3 and 0 < (x - 11)//4 < m
    if S == "C": return x % 4 == 3 and 0 < (x - 15)//4 < m
    return 0 < (x - 1)//2 < m
def ext_mark(m, maxsteps=400):
    x = m
    for j in range(maxsteps):
        if j and x < m: return None
        for S in "DABC":
            if helper_ok(S, x, m) and reach(S, x): return (j, S)
        x = T(x)
    return None
tot = {7: 0, 11: 0, 15: 0}; at0 = {7: 0, 11: 0, 15: 0}; later = {7: 0, 11: 0, 15: 0}; sets = {}; js = {}; un = {7: [], 11: [], 15: []}
for n in range(25, 1 << 22, 2):
    if not cand(n): continue
    c = n % 16; tot[c] += 1
    r = ext_mark(n)
    if r is None:
        if len(un[c]) < 6: un[c].append(n)
        continue
    if r[0] == 0: at0[c] += 1
    else:
        later[c] += 1; sets[(c, r[1])] = sets.get((c, r[1]), 0) + 1; js[(c, min(r[0], 12))] = js.get((c, min(r[0], 12)), 0) + 1
for c in (11, 7, 15):
    print("candidates = %2d mod 16 below 2^22: %6d ; marked at m itself: %5d ; marked first at a later site before descent: %5d ; together %.2f%% ; least unmarked: %s" % (c, tot[c], at0[c], later[c], 100*(at0[c] + later[c])/tot[c], un[c]))
print("later-site marks by (class, set):", dict(sorted(sets.items())))
print("later-site marks by (class, clock of the site, 12 = 12 or more):", dict(sorted(js.items())))
T_ = sum(tot.values()); M_ = sum(at0.values()) + sum(later.values())
print("all candidates 23 < n < 2^22: %d ; marked in the extended sense: %d (%.2f%%) ; unmarked: %d (%.2f%%)" % (T_, M_, 100*M_/T_, T_ - M_, 100*(T_ - M_)/T_))
# the class 11 mod 16 row 'D at the site T^3 x': helper h = (9x - 3)/16
ok = True; cnt = 0
for x in range(27, 1 << 18, 16):
    y = T(T(T(x))); assert y == (9*x + 5)//8
    if reach("D", y):
        cnt += 1; h = (y - 1)//2
        ok &= (16*h == 9*x - 3 and 0 < h < x)
        a, b = y, h; met = False
        for _ in range(400):
            a = T(a)
            if a == b or T(b) == a: met = True; break
            b = T(b)
        # equal-time check: T^(j+3) y = T^(j+2) h at the D stop
        s = y; e = h; st = 0
        while s % 8 != 5: s = T(s); e = T(e); st += 1
        ok &= (T(T(T(s))) == T(T(e)))
print("row 'x = 11 mod 16, D mark at y = T^3 x = (9x+5)/8, helper h = (y-1)/2 = (9x-3)/16 < x': holds on all %d such x below 2^18: %s" % (cnt, ok))
# explicit smallest rows of this kind, with no descent of x before the merge
def check_row(r, mod, site_clock, num, den, S, Su):
    ok = True; nd = True
    for t in range(0, 3000):
        x = r + mod*t
        h = (num[0]*x + num[1])
        if h % den: ok = False; break
        h //= den
        a = x
        for j in range(S):
            a = T(a)
            if a < x and j + 1 <= S: nd = False
        b = h
        for _ in range(Su): b = T(b)
        ok &= (a == b and 0 < h < x)
    return ok, nd
print("row R11: x = 411 mod 512, helper (9x - 3)/16, T^9 x = T^5 helper: (holds, x never below its start through clock 9) =", check_row(411, 512, 3, (9, -3), 16, 9, 5), "; 411 is a candidate:", cand(411), "; candidates in the class below 2^22:", sum(cand(n) for n in range(411, 1 << 22, 512)))
# class 7 mod 16: site y = T^4 x = (27x + 19)/16, helper (y - 1)/2 = (27x + 3)/32; smallest class with a D mark at y and no descent
best = None
for S in range(8, 14):
    for r in range(7, 1 << S, 16):
        x = r + (1 << S)*3
        y = T(T(T(T(x))))
        if y % 2 == 0: continue
        s = y; st = 0
        while s % 8 != 5 and s % 2 == 1 and st < S: s = T(s); st += 1
        if s % 8 != 5 or 4 + st + 3 != S: continue
        ok, nd = check_row(r, 1 << S, 4, (27, 3), 32, S, S - 5)
        if ok and nd and any(cand(n) for n in range(r, 1 << 22, 1 << S)): best = (r, S); break
    if best: break
print("row R7: smallest class inside 7 mod 16 with a D mark at y = T^4 x, no descent, containing candidates: x = %d mod 2^%d, helper (27x + 3)/32, T^%d x = T^%d helper ; check: %s ; candidates below 2^22: %d" % (best[0], best[1], best[1], best[1] - 5, check_row(best[0], 1 << best[1], 4, (27, 3), 32, best[1], best[1] - 5), sum(cand(n) for n in range(best[0], 1 << 22, 1 << best[1]))))
# control 3x-1: the same extended rule (D only, mirrored: stop at 3 mod 8, helper (x+1)/2 < m) on the cycle minima
def Nn(x): return (3*x - 1)//2 if x & 1 else x//2
for m in (5, 17):
    x = m; res = None
    for j in range(40):
        if x % 2:
            s = x; st = 0
            while s % 2 == 1 and s % 8 != 3 and st < 60: s = Nn(s); st += 1
            if s % 8 == 3 and (x + 1)//2 < m: res = (j, x, (x + 1)//2)
            if s % 8 == 3 and res is None: last = (j, x, (x + 1)//2)
        x = Nn(x)
    print("control 3x-1, m = %d: a site with a D path and helper below m: %s ; (a site with a D path but helper not below m: %s)" % (m, res, locals().get("last")))
    if "last" in dir(): del last
okc = all(Nn(Nn(Nn(Nn(Nn(Nn(Nn(Nn(Nn(x))))))))) == (lambda h: Nn(Nn(Nn(Nn(Nn(h))))))((9*x + 3)//16) for x in range(101, 200000, 512))
print("control 3x-1: mirrored row x = 101 mod 512, helper (9x + 3)/16: N^9 x = N^5 helper:", okc, "; 5 and 17 are not 101 mod 512")
