#!/usr/bin/env python3
"""abc map, check 1 (Dingus113, 15 Dec 2026). Stdlib only, exact integers.

Segment of an orbit of T_d(n) = n/2 or (3n+d)/2 (d = 1 is Collatz), Gu's notation:
  x odd,  x + d = 2^k * a  (a odd, k >= 1 ones),  peak 3^k a - d,
  l = v2(3^k a - d),  x' = (3^k a - d)/2^l,  x' + d = 2^k' * a'.
Exact relation (E):  3^k a + d(2^l - 1) = 2^(l+k') a'.

abc on (E) (three terms) gives, for eps = 1/(n+1) and constant K:
  k'(1+eps) <= (1+2 eps) log2|a| + eps*log2(3)*k + log2 K + (1+eps) log2 6 + eps + O(log|d|)
The four-term S-unit theorem (Evertse 1984, from the Subspace theorem; ineffective) gives
  k' + l <= (1+eps) log2|a| + eps*log2(3)*k + C_eps.
We print the constants these inequalities actually need on tested integers
  E3(eps) = max [ k'(1+eps) - (1+2eps) log2|a| - eps*log2(3)*k ],
  E4      = max [ k' + l - log2|a| ],
for all odd x below a bound and for random large x, in worlds d = 1, 5, -1.
Nothing here proves an inequality; it shows the observed constants are small in every world
(the inequality is world-blind) while the released abc constant is 2^(2^(2^(12n+90))).
"""
import math, random, sys
L3 = math.log2(3)

def v2(n):
    return (n & -n).bit_length() - 1

def seg(x, d):
    y = x + d
    if y == 0: return None
    k = v2(y); a = y >> k
    p = 3**k * a - d
    if p == 0: return None
    l = v2(p); x2 = p >> l
    y2 = x2 + d
    if y2 == 0: return None
    k2 = v2(y2); a2 = y2 >> k2
    assert 3**k * a + d*((1 << l) - 1) == (a2 << (l + k2))   # relation (E), exact
    return k, a, l, k2, a2

def scan(xs, d, epss):
    e3 = {e: (-1e9, None) for e in epss}; e4 = (-1e9, None)
    for x in xs:
        s = seg(x, d)
        if s is None: continue
        k, a, l, k2, a2 = s
        la = math.log2(abs(a))
        t = k2 + l - la
        if t > e4[0]: e4 = (t, (x, k, l, k2))
        for e in epss:
            u = k2*(1+e) - (1+2*e)*la - e*L3*k
            if u > e3[e][0]: e3[e] = (u, (x, k, l, k2))
    return e3, e4

def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 22
    epss = (0.5, 0.25, 0.125)
    random.seed(20261215)
    big = [random.getrandbits(256) | 1 for _ in range(200000)]
    # adversarial large inputs: x = 2^k a - d with small a (long first run)
    adv = [(a << k) - 1 for k in range(1, 400) for a in range(1, 200, 2)]
    for d in (1, 5, -1):
        for name, xs in (("all odd x < 2^%d" % N, range(1, 1 << N, 2)),
                         ("200000 random 256-bit odd x", big),
                         ("x = 2^k a - d, k < 400, odd a < 200", [x + 1 - d for x in adv])):
            xs = [x for x in xs if x > 0] if not isinstance(xs, range) else xs
            e3, e4 = scan(xs, d, epss)
            print("world 3x%+d | %s" % (d, name))
            print("   E4 = max(k'+l-log2 a) = %.3f at (x,k,l,k')=%s" % (e4[0], str(e4[1])[:60]))
            for e in epss:
                print("   eps=%.3f  E3 = %.3f at %s" % (e, e3[e][0], str(e3[e][1])[:60]))
    # growth rate from k' <= (1+eps')A + eps*L3*k,  A' <= A + L3*k - k'
    print("ideal slope 0.5*ln(log2 3) = %.6f ; Gu's slopes 0.348508, 0.324274, 0.319658 ; Gu's beta 0.2308"
          % (0.5*math.log(L3)))
    for n in (1, 3, 7, 15, 63, 1023):
        e = 1/(n+1); c1 = (1+2*e)/(1+e); c2 = e*L3/(1+e)
        # worst case k' = c1*A + c2*k, A' = A + L3*k - k' : matrix on (k, A)
        m = ((c2, c1), (L3 - c2, 1 - c1))
        tr = m[0][0] + m[1][1]; det = m[0][0]*m[1][1] - m[0][1]*m[1][0]
        lam = (tr + math.sqrt(tr*tr - 4*det))/2
        print("   n=%d eps=1/%d: growth factor per segment <= %.5f (slope %.5f); log2 log2 log2 K = %d"
              % (n, n+1, lam, math.log(lam), 12*n + 90))

if __name__ == "__main__":
    main()
