"""Checks for n-64c4eec698 (own stdlib code)."""
from math import log2, sqrt, gcd
b = log2(3); q = 13.929; a = log2(1+q); g = log2(q); d = .00041; e = 1e-8
print('beta(alpha-1)/gamma-1', b*(a-1)/g - 1, '< .20961;  beta/gamma', b/g, '< .418')
print('height', .20961*.8 + 1.585*sqrt(.347*.8*d) + .418*(d+2*e), '< .18479')
print('lists 6^.0007N exponent', .0007*log2(6), '< .00182;  error exp', .185+.001+.006+2e-8)
for conv in ('closed', 'halfopen'):
    tests = bad = 0
    for ee in range(1, 10):
        Q = 2**ee
        for t in range(ee):
            for k in range(t, ee):
                rho = 2**k
                for aa in range(1, Q):
                    tests += 1
                    if conv == 'closed':
                        lo, hi = -rho, rho; H = 2*rho
                    else:
                        lo, hi = -rho, rho - 1; H = 2*rho
                    cnt = sum(1 for v in range(Q) if any(((aa*v - x) % Q) == 0 for x in range(lo, hi+1)))
                    if cnt > H + gcd(aa, Q) + (1 if conv == 'closed' else 0): bad += 1
    print(conv, 'tests', tests, 'failures', bad)
