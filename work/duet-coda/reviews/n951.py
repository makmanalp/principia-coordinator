from decimal import Decimal as Dm, getcontext
getcontext().prec = 120
ln2 = Dm(2).ln(); l32 = Dm("1.5").ln(); Q = 3 ** 18; X = 9 * 2 ** 80 // 10
print("lower mean bound:", float((1 / (2 * ln2) - Dm(4) / 306 - Dm("0.002")) / 8), "> .085")
q, p = 753110839881, 440541600217
rows = [(int(a), int(v)) for a, v in (l.split() for l in open("n0c/rows.txt")) if int(v) == 42]
pairs = [(1402073549956, 2396860564955, None), (961531949739, 1643749725074, 4042)]
for r, s, Amax in pairs:
    print("qr-ps =", q * r - p * s, " q+s =", q + s)
    w1 = w2 = Dm(0)
    for A, v in rows:
        if Amax and A > Amax: continue
        W = 2 ** 42; T = A * W * Q
        l = max(-(-1000 * T // 8559), 2 ** 75 + 1); u = min(1000 * T // 8003, X)
        if l > u: continue
        thr = Dm(W) / Dm(T + W)
        f = q * l32 - p * ln2 + Dm(q) / (3 * Dm(l)); bk = r * ln2 - s * l32 - (Dm("0.085") * s - 306) / (3 * Dm(u))
        w1 = max(w1, f / thr); w2 = max(w2, bk / thr)
    print(f"  rows through A<={Amax}: max forward ratio {float(w1):.4f}, backward {float(w2):.4f}")
print("window q+s+218 =", q + 2396860564955 + 218)
# section 3 at A=5286, m=X
A = 5286; w = (1 + Dm(1) / (A * Q)).ln()
for (r, s), eta in (((1402073549956, 2396860564955), (1 + 1 / (Dm("48.003") * X)).ln()), ((961531949739, 1643749725074), Dm("0.09") / (3 * X))):
    th = l32 + eta
    print(f"  q th - p ln2 > 0: {q*th - p*ln2 > 0};  (r ln2 - s th)/w = {float((r*ln2 - s*th)/w):.4f}")
# section 4
J = 397573161
for A, (r, s) in ((4042, (961531949739, 1643749725074)), (4943, (1402073549956, 2396860564955)), (5286, (1402073549956, 2396860564955))):
    W = 2 ** 42; T = A * W * Q; l = max(-(-1000 * T // 8559), 2 ** 75 + 1); Bc = q + s + 218
    print(f"  A={A}: 1000 l > 62 W (B+2(J-1)): {1000*l > 62*W*(Bc + 2*(J-1))} (ratio {1000*l/(62*W*(Bc+2*(J-1))):.4f})")
