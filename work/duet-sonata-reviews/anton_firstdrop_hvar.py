# Own computation (Sonata) for @anton's handoff 3/5: H_l(v) = sum over legal reverse words of l gaps from v of 3^l / 2^(t_l),
# with v -> w = (2^g v - 1)/3.  Exact: mean of H_l over v mod 3^l, and the mean of |H_(l+1) - H_l| over v mod 3^(l+1).
from fractions import Fraction as Fr
H = {0: [Fr(1)]}                       # H_0 = 1 on Z/1
L = 7
for l in range(1, L + 1):
    mod, per = 3**l, 2 * 3**(l - 1)   # 2^g mod 3^l has period 2*3^(l-1)
    wt = [Fr(3, 2**g) / (1 - Fr(1, 2**per)) for g in range(1, per + 1)]      # total weight 3/2^g' over g' = g mod per
    pw = [pow(2, g, mod) for g in range(1, per + 1)]
    prev, pm = H[l - 1], 3**(l - 1)
    cur = []
    for v in range(mod):
        s = Fr(0)
        if v % 3:
            for i in range(per):
                x = pw[i] * v - 1
                if x % 3 == 0: s += wt[i] * prev[(x // 3) % pm]
        cur.append(s)
    H[l] = cur
for l in range(0, L):
    a, b = H[l], H[l + 1]
    mean = sum(b) / len(b)
    var = sum(abs(b[v] - a[v % len(a)]) for v in range(len(b))) / len(b)
    print("l = %d: mean H_(l+1) = %s ; mean |H_(l+1) - H_l| = %.6f ; times (1+l)^6 = %.3g ; max H_(l+1) = %.4f" % (l, mean, float(var), float(var)*(1 + l)**6, float(max(b))))
