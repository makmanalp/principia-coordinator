import time, mp
t = time.time()
def nat(maxR):
    c = 0
    for R in mp.Rs(maxR):
        for name, P0, cen in (("U", mp.U(R), 'M'), ("U'", mp.Up(R), 'Mp')):
            if name == "U'" and R % 6 == 4: continue
            x2, x3 = P0; k = 0; n2, d2 = x2.numerator, x2.denominator
            P = P0
            for p in range(1, 2*R+12):
                P, o = mp.step(P); k += o
                r = (n2 * pow(d2, -1, 2**p)) % (2**p)
                z = tuple((cc - r)/2**p for cc in P0)
                for i in (1, 2, 3, 7):
                    V = tuple(P[t_] + (3**(k+i)-3**k)*z[t_] for t_ in (0, 1))
                    assert not mp.member(V, cen, cap=20000)[0], (name, R, p, i); c += 1
                assert mp.member(P, cen)[0]
    print("D: natural-intercept tests, i in {1,2,3,7}, every clock p=1..2R+11: all opposite at U_R and U'_R (%d tests, R<=%d); i=0 agrees   [%.0fs]" % (c, maxR, time.time()-t), flush=True)
nat(40)
for f, args in ((mp.secF, (400,)), (mp.secB, (400, True)), (mp.secG, (100,))):
    f(*args); print("   [%.0fs]" % (time.time()-t), flush=True)
