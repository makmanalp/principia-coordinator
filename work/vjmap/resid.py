#!/usr/bin/env python3
"""WalletUnifiedResidual.Residual J, literally from the Lean definitions, on integers x < N, for several J.
Checks (exact, pointwise):
  (1) x not in Residual J  =>  x is a ticket caller, a literal b, or T^i(x) = T^i(9x-1) for some i (equal clocks);
  (2) hence NeverEM := {Bottom, x = 1 mod 9, no equal-clock merge ever} minus tickets/literal is inside Residual J
      for every J, and Residual J minus NeverEM consists of buyers with Q(P, x) true outright.
Usage: python3 -I resid.py [N]   (default 300000)"""
import sys
N = int(sys.argv[1]) if len(sys.argv) > 1 else 300000
def T(n): return n//2 if n % 2 == 0 else (3*n + 1)//2
def check(n, x, y):
    for _ in range(n):
        if x == y: return True
        x, y = T(x), T(y)
    return x == y
def ever(x, y, cap=100000):          # equal-clock merge at any clock; both orbits end in the cycle 1,2
    for i in range(cap):
        if x == y: return i
        if x <= 2 and y <= 2: return None
        x, y = T(x), T(y)
    raise RuntimeError
TICKETS = [(19252, 39582418599936), (9595, 5188146770730811392), (12754, 664082786653543858176)]
LIT_B = (48466, 3133535724441118820838408192); LIT_A = (327160, 21151366139977552040659255296)
def ticket(b): return any(b % s == b0 for b0, s in TICKETS)
def residual(J, x):
    markU = check(J(x), 64*x, 576*x - 1) or ticket(x)            # mark J (64x): Test r (64x) <=> Caller r x
    if markU and check(J(x), 9*x - 1, 6561*x - 1): return False  # WalletUniformScale.accepts
    if ticket(x): return False
    if x % 288 == 82:
        u = (x - 82)//288; a = 568 + 1944*u
        cheap = check(J(u), a, 9*a - 1) or a % LIT_A[1] == LIT_A[0]
        if cheap and check(J(u), a - 15, 9*a - 1): return False  # WalletNativeAffordable.accepts
    if x % LIT_B[1] == LIT_B[0]: return False
    return True
def log2(n): return n.bit_length() - 1 if n else 0
Js = [('log2', log2), ('4*log2', lambda n: 4*log2(n)), ('16*log2', lambda n: 16*log2(n)), ('n (identity)', lambda n: n)]
bott = [x for x in range(1, N) if x % 9 == 1 and (x % 288 in (244, 82) or x % 144 == 91)]
em = {x: ever(x, 9*x - 1) for x in bott}
never = [x for x in bott if em[x] is None and not ticket(x) and x % LIT_B[1] != LIT_B[0]]
print('N = %d: Bottom callers %d, NeverEM %d (first: %s)' % (N, len(bott), len(never), never[:8]))
h1 = lambda x: x % 576 == 82
for name, J in Js:
    res = [x for x in bott if residual(J, x)]
    s = set(res)
    assert all(x in s for x in never), 'NeverEM not inside Residual'
    extra = [x for x in res if em[x] is None and x not in set(never)]
    assert not extra
    print('J = %-13s |Residual J| = %6d  (height-one floor 82 mod 576: %6d);  Residual minus NeverEM (all equal-clock merged later) = %d'
          % (name, len(res), sum(map(h1, res)), len(res) - len(never)))
