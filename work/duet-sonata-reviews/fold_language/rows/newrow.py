# Own computation (Sonata) for part m-7def239add35: the first companion rows with a >= 1 that merge before any descent, in 11 and 7 mod 16.
import sys
sys.setrecursionlimit(100000)
exec(open("exhaustive.py").read().split("AMAX = ")[0])          # T, nondesc_classes, back
exec(open("rows_final.py").read().split("def row(")[0].split("def run(")[0].replace("import sys", ""))   # N
src = open("rows_final.py").read()
exec(src[src.index("def run("):src.index("def row(")])          # run, candidate test, language marks
def rows_at(res16, S, amin=1, amax=8):
    out = []
    for r in nondesc_classes(res16, S):
        x, k = r, 0
        for _ in range(S): k += x & 1; x = T(x)
        for a in range(amin, amax + 1):
            lst = []
            back(x, S - a, k, lst)
            for u0 in lst: out.append((r, r - (u0 << a), a, k, x))
    return out
for res16 in (11, 7):
    S = 23
    rows = rows_at(res16, S)
    print("class %d mod 16, clock %d: rows with a >= 1: %d ; companions: %s" % (res16, S, len(rows), sorted({(c, a) for _, c, a, _, _ in rows})))
    rows.sort()
    shown = 0; unmarked_classes = 0; withcand = 0
    for r, c, a, k, A in rows:
        ok = True
        for t in range(1, 400):
            x = r + (t << S); u = (x - c) >> a
            y, kx, wx = run(x, S); z, ku, wu = run(u, S - a)
            ok &= (y == z and kx == ku == k and (x - c) % (1 << a) == 0 and 0 < u < x)
            # no descent of x before the merge
            xx = x
            for j in range(S):
                xx = T(xx)
                if xx < x: ok = False
        members = [r + (t << S) for t in range(0, 64)]
        cands = [n for n in members if n > 23 and cand(n)]
        lm = sum(lang_marked(n) for n in members[:16])
        unmarked_classes += (lm == 0); withcand += bool(cands)
        if shown < 3:
            shown += 1
            print("   x = %d mod 2^%d, u = (x - %d)/%d: holds with no earlier descent on 399 members: %s ; odd count %d ; T^%d x = %d + 3^%d t ; 3^%d / 2^%d = %.3f ; candidates among the first 64 members: %d ; first 16 members marked by the four-set language: %d" % (
                r, S, c, 1 << a, ok, k, S, A, k, k, S, 3**k / 2**S, len(cands), lm))
        else:
            assert ok
    print("   all %d rows verified the same way ; classes whose first 16 members are all unmarked by the four-set language: %d ; classes with a candidate among the first 64 members: %d" % (len(rows), unmarked_classes, withcand))
    # control for the first row: mirrored class and companion in 3x-1
    r, c, a, k, A = rows[0]
    rm = (-r) % (1 << S); okc = True
    for t in range(1, 300):
        x = rm + (t << S); u = (x + c) >> a
        y, kx, _ = run(x, S, N); z, ku, _ = run(u, S - a, N)
        okc &= (y == z and kx == ku)
    print("   control 3x-1: x = %d mod 2^%d, u = (x + %d)/%d: N^%d x = N^%d u: %s ; u < x needs x > %d ; cycle minima 5, 17 in the class: %s" % (rm, S, c, 1 << a, S, S - a, okc, c, [m for m in (5, 17) if m % (1 << S) == rm]))
# one explicit member
r, S = 1459995, 23
n = next(r + (t << S) for t in range(0, 4000) if cand(r + (t << S)))
y, k, wx = run(n, S); z, ku, wu = run((n - 5)//2, S - 1)
xx, mn = n, n
for _ in range(S): xx = T(xx); mn = min(mn, xx)
print("example: least candidate in 1459995 mod 2^23 is n = %d ; T^23 n = %d ; u = (n-5)/2 = %d ; T^22 u = %d ; equal: %s ; odd counts %d, %d ; least value of T^j n for j <= 23: %d (>= n: %s) ; marked by the four-set language: %s" % (n, y, (n - 5)//2, z, y == z, k, ku, mn, mn >= n, lang_marked(n)))
print("   word of x (23 steps): %s ; word of u (22 steps): %s" % (wx, wu))
