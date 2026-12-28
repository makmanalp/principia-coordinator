"""Replay of n-1a8b021361 constants (own stdlib code)."""
from decimal import Decimal as Dm, getcontext
getcontext().prec = 90
N = 2800
ln2 = Dm(2).ln(); ln3 = Dm(3).ln()
total = Dm(0)
three_pow = [Dm(1)]
for o in range(1, N+1): three_pow.append(three_pow[-1]*3)
from math import comb
for n in range(1, N+1):
    # o minimal with 3^o > 2^n
    o0 = 0
    while 3**o0 <= 2**n: o0 += 1
    qn = Dm(0)
    for o in range(o0, n+1):
        qn += Dm(comb(n, o)) / three_pow[o]
    total += qn / n
tail = Dm('0.966')**(N+1) / ((N+1)*(1-Dm('0.966')))
lo = 4*total.exp() - 3
hi = 4*(total + tail).exp() - 3
print('4A(1)-3 lower', str(lo)[:40])
print('4A(1)-3 upper', str(hi)[:40])
th = Dm(2).ln()/Dm(3).ln()
D = ln2 + th*th.ln() + (1-th)*(1-th).ln()
print('1/D', str(1/D)[:34])
