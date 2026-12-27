"""Numeric control of 3740c514: Q^-2 sum_a |sum_{j<Q/2} e(j theta_a)|^2, theta_a=(a+qI)/Q, I=B/3^J from Q T^n a = 3^J a + B. Own stdlib script."""
import math, sys
for n in range(int(sys.argv[1]), int(sys.argv[2]) + 1):
    Q = 1 << n; q = (7 / 8) ** n; half = Q // 2
    tot = 0.0; tot0 = 0.0
    for a in range(Q):
        # track T^n on the class of a: x -> (3^J a + B)/2^k via the actual integer a
        J = 0; B = 0; x = a; k = 0
        for _ in range(n):
            if x % 2: x = (3 * x + 1) // 2; B = 3 * B + 2 ** k; J += 1
            else: x //= 2
            k += 1
        # now Q*T^n(a) = 3^J a + B with B accumulated as sum 3^{..} 2^{..}
        I = B / 3 ** J
        def term(th):
            s = math.sin(math.pi * th)
            if abs(s) < 1e-300: return 0.25
            return (math.sin(math.pi * th * half) / s) ** 2 / Q ** 2
        tot += term((a + q * I) / Q); tot0 += term(a / Q)
    print(f'n={n}: shifted {tot:.6f}  unshifted {tot0:.6f}  (target 3/8 = 0.375 if E=0)', flush=True)
