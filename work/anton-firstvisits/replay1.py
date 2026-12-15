"""Independent replay of anton's claim (1) (msg c969a9c7, PDF 580e1430 pp.2-3).
Own code; constants typed from the note/PDF. T(2u)=u, T(2u+1)=3u+2.
Direct iteration of every start to its first visit of the target (no affine shortcut),
plus an affine check of the whole family T^268(b_{K+2^268 u+i}) = B + 3^136 u."""
import sys
R = 93151149510876998720814749847874366452348576331137205233883290363433137038819400
C = 30385754045960259868326617191482494879413312926751404148410632885
K = int("3302933482689005669482881271456672017358455049" "26369080386692422411639226541408328")
B = int("5387057753025155202833753201760501492246402959" "1836598832597897003")
TT = int("3175999733365183385677968654719181225137808648" "069151582220402006990112300572475464")
L = 3**136
NB = 4365

def first_visit(x, y, cap):
    """first step s<=cap with T^s(x)==y, and odd count before it; None if not by cap"""
    h = 0
    for s in range(cap + 1):
        if x == y:
            return s, h
        if x & 1:
            x = (3 * x + 1) >> 1; h += 1
        else:
            x >>= 1
    return None

def T_n(x, n):
    h = 0
    for _ in range(n):
        if x & 1: x = (3*x+1)>>1; h += 1
        else: x >>= 1
    return x, h

out = []
t = R + 13 * 2**267
out.append(("t = R + 13*2^267 equals PDF t", t == TT))
out.append(("K = R + 2^267", K == R + 2**267))
out.append(("t = K + 6*2^268", t == K + 6 * 2**268))

# note n-130f06c660 identity at u=0: T^267(b_i) = T^267(9b_i-1) = C, counts 134/132
ok = True
for i in range(NB):
    b = 9 * (R + i) + 1
    v1 = T_n(b, 267); v2 = T_n(9*b-1, 267)
    if not (v1 == (C, 134) and v2 == (C, 132)): ok = False; print("267 fail", i, v1[1], v2[1])
out.append(("note identity T^267 = C, counts 134/132, all 4365 i, u=0", ok))
# neighbours outside the block
for i in (-1, NB):
    b = 9 * (R + i) + 1
    out.append((f"neighbour i={i} fails identity", T_n(b,267)[0] != T_n(9*b-1,267)[0]))

# main claim: first visit to 1 at step 1320, odd counts 660/658, all 8730 starts
fails = 0; counts = set()
for i in range(NB):
    b = 9 * (t + i) + 1
    r1 = first_visit(b, 1, 1400); r2 = first_visit(9*b-1, 1, 1400)
    counts.add((r1, r2))
    if r1 != (1320, 660) or r2 != (1320, 658): fails += 1
out.append(("all 8730 first visit 1 at 1320 with 660/658", fails == 0))
print("distinct (first-visit,odd) pairs:", counts)
# also: values at step 268 are B + L*6
b = 9*t+1
out.append(("T^268 = B+6L both arms (i=0)", T_n(b,268)[0] == B+6*L == T_n(9*b-1,268)[0]))

# other targets: direct iteration from every start (cap = clock)
rows = [(5,127,1330),(7,459,1336),(11,131,1324),(17,13,1306),(31,273,1322),(161,105,1304)]
for y,u,A in rows:
    tt = K + 2**268*u; bad = 0
    for i in range(NB):
        b = 9*(tt+i)+1
        r1 = first_visit(b, y, A); r2 = first_visit(9*b-1, y, A)
        if r1 != (A, A//2) or r2 != (A, A//2-2): bad += 1
    out.append((f"target {y} lift {u}: all 8730 first visit at {A}, counts {A//2}/{A//2-2}", bad == 0))

# affine family check, all u at once: track arms as x + l*u over 268 steps.
# parity of x+l*u is that of x as long as l even; record any step where l odd.
okf = True; earlier = 0
for i in range(NB):
    for a, c, v in ((9,1,134),(81,8,132)):
        x, l, h = a*(K+i)+c, a*2**268, 0
        for j in range(268):
            if l & 1: okf = False; break
            # earlier visit to B+L*u' for some u'>=0 at same u? need x+l*u == B+L*u -> u=(B-x)/(l-L)
            num, den = B - x, l - L
            if den != 0 and num % den == 0 and num // den >= 0: earlier += 1
            if x & 1: x, l, h = (3*x+1)//2, 3*l//2, h+1
            else: x, l = x//2, l//2
        if (x, l, h) != (B, L, v): okf = False
out.append(("affine: T^268 = B + 3^136 u for every u>=0, all arms, counts 134/132", okf))
out.append(("affine: no earlier coincidence with B+Lu at the same u", earlier == 0))
for k, v in out: print("PASS" if v else "FAIL", k)
