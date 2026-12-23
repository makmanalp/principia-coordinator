"""Required K for the per-shape part-19 count to drop below 1, as a function of xi (float, exploration).
R(xi) = min over (eta,tau,gam) of T / (e^{eta n xi} - e^{eta n gam}); count < 1 iff K > R(xi)."""
import math, sys
sys.path.insert(0, __import__("os").path.dirname(__file__))
from pershape import log_T  # noqa: E402
X = 2.0**71
n = int(sys.argv[1]); xis = [float(a) for a in sys.argv[2:]]
for xi in xis:
    best = (math.inf, None)
    for gf in (0.4, 0.6, 0.8, 0.9):
        gam = gf * xi
        for tf in (0.3, 0.6, 0.9):
            tau = tf * gam / 0.586
            if n / tau > 4000:
                continue
            for eta in (0.25, 0.5, 1, 1.5, 2, 3, 4, 6, 8):
                try:
                    lT = log_T(X, eta, tau, gam, n)
                except (OverflowError, ValueError, ZeroDivisionError):
                    continue
                a, b = eta * n * xi, eta * n * gam
                v = lT - a - math.log(-math.expm1(b - a))
                if v < best[0]:
                    best = (v, (eta, round(tau, 5), round(gam, 5)))
    print(f"n={n} xi={xi}: log10 R = {best[0]/math.log(10):.2f} at {best[1]}", flush=True)
