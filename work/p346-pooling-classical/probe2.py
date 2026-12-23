import math, sys, time
sys.path.insert(0, __import__("os").path.dirname(__file__))
from pershape import log_count, log_T  # noqa: E402
from decimal import Decimal
X = 2.0**71
S, K = 217976794617, 137528045312
lam = S * Decimal(2).ln() - K * Decimal(3).ln()
xi = float(3 * Decimal(2) ** 71 * lam / K)
n = int(sys.argv[1]) if len(sys.argv) > 1 else 42
print("xi", xi, "n", n, flush=True)
for gf, tf in [(0.5, 0.5), (0.7, 0.5), (0.5, 0.8), (0.8, 0.8)]:
    gam = gf * xi; tau = tf * gam / 0.586
    t0 = time.time()
    lT = log_T(X, 1.0, tau, gam, n)
    for eta in (1, 4, 16, 64, 256):
        v = log_count(S, K, X, eta, tau, gam, n)
        print(f"gam={gam:.4f} tau={tau:.4f} eta={eta}: log10 count={v/math.log(10):.2f}", flush=True)
    print("  time per T", (time.time()-t0)/6, flush=True)
