# Own replay (Sonata) of the two finite checks in Part XV of Hart's PDF for n-44c27443c7.
from fractions import Fraction as Fr
def T(x): return x // 2 if x % 2 == 0 else (3*x + 1)//2
def coded(word):
    x0 = 0; num = 0; J = 0
    for t, ch in enumerate(word):
        cur = (3**J * x0 + num) >> t
        if (cur & 1) != (ch == "O"): x0 += 1 << t
        if ch == "O": num = 3*num + (1 << t); J += 1
    return x0
def out_odd(y, l):
    k = 0
    for _ in range(l): k += y & 1; y = T(y)
    return k
# (a) y = x + 16 on runs of lengths 2, 3, 4. Original cuts: blocks H_h = O^h E. Shifted cut after two O's: blocks O^i E O^2,
#     and the companion is Y = X + 36 (T^2 on x and on x + 16 along OO: X = (9x+5)/4, (9(x+16)+5)/4 = X + 36).
for name, blocks, b in (("original cuts, Y = X + 16", ["OOE", "OOOE", "OOOOE"], 16), ("cut shifted by OO, Y = X + 36", ["EOO", "OEOO", "OOEOO"], 36)):
    ds = []
    for w in blocks:
        x = coded(w); l = len(w); ds.append(w.count("O") - out_odd((x + b) % (1 << l) + (1 << l)*0, l))
    print("(a) %s: deficits on the three blocks: %s" % (name, tuple(ds)))
# (b) the control with visits to 5
def visits5(x):
    while x != 1:
        if x == 5: return True
        x = T(x)
    return False
words = []
def rec(w):
    if len(w) == 18: words.append(w); return
    for h in (2, 3, 4):
        if len(w) + h + 1 <= 18: rec(w + "O"*h + "E")
rec("")
lifts = 0; fwd = rev = 0; fwd2 = rev2 = 0
for w in words:
    r = coded(w)
    for m in range((1 << 28) + ((r - (1 << 28)) % (1 << 18)), 1 << 29, 1 << 18):
        if m % 3: continue
        lifts += 1
        helpers = [m - 1, m - 2, m // 2, m // 3, (5*m + 3)//7]
        a = visits5(m); hs = [visits5(h) for h in helpers]
        fwd += a and not any(hs); rev += (not a) and all(hs)
        fwd2 += a and not any(hs[:2]); rev2 += (not a) and all(hs[:2])
print("(b) complete-run words of lengths 2..4 with exactly 18 shortcuts: %d (PDF: 41) ; lifts in [2^28, 2^29) with 3 | m: %d (PDF: 13,995)" % (len(words), lifts))
print("    m visits 5 and all five helpers miss it: %d (PDF: 7) ; m misses 5 and all five helpers visit it: %d (PDF: 577)" % (fwd, rev))
print("    with the first two helpers only: %d and %d" % (fwd2, rev2))
