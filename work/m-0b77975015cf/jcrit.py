# Integer criterion for gate-free merges between lines X_n = 3^n m - 1 (profile (2;2,4), v half).
# J(x) = (#T-steps to reach 1) - 2*(#odd steps), T(x)=x/2 or (3x+1)/2.  G(n) = J(3^n m - 1) - 2n.
import random, sys
def J(x):
    assert x > 0
    s = o = 0
    while x != 1:
        if x & 1: x = (3*x+1) >> 1; o += 1
        else: x >>= 1
        s += 1
    return s - 2*o, s, o
def T(x): return (3*x+1)>>1 if x&1 else x>>1
def Tk(x,k):
    for _ in range(k): x=T(x)
    return x
if __name__ == '__main__':
    # (1) the six uniform certificates of n-c423fa2f66 satisfy the criterion and the affine identity
    for K,r in [(21,2079341),(21,2091215),(22,3652205),(22,481483),(22,2615503),(22,1444449)]:
        ok = all(Tk(3**8*(r+j*2**K)-1,K)==Tk(r+j*2**K-1,K) for j in range(50))
        d = [J(3**8*(r+j*2**K)-1)[0]-J(r+j*2**K-1)[0] for j in range(50)]
        print(K, r, 'identity', ok, 'Jdiff set', set(d))
    # (2) criterion <=> existence of a class identity, brute force on small cases
    random.seed(1); bad = 0; tot = 0; pos = 0
    for it in range(4000):
        k = random.randrange(1,6); N = random.randrange(3, 4000)
        x, y = 3**k*N-1, N-1
        crit = J(x)[0] == J(y)[0] + 2*k
        # direct: exists t <= 400 with T^t equal on the class N mod 2^t (test 3 members)
        found = False; a, b = x, y
        mem = [(3**k*(N+j*2**400)-1, N+j*2**400-1) for j in (1,2,5)]
        for t in range(1, 400):
            a, b = T(a), T(b); mem = [(T(p),T(q)) for p,q in mem]
            if a == b and all(p==q for p,q in mem): found = True; break
        tot += 1; pos += found; bad += (found != crit)
    print('criterion vs direct class identity:', tot, 'cases', pos, 'served', bad, 'mismatches')
