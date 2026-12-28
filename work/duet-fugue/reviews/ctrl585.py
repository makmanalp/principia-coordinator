"""Independent replay of n-585ed2a794 section 5 (own stdlib code, from the note's text)."""
from math import gcd, log2
K, S, L, h = 78670, 124689, 16, 36
C = 2**100; B = 2**80
t = 1208936471288900886605168
A = 4500313955520556049333800
d = h*S % K
beta = log2(3)
print('d', d, 'K(S-K beta)~', K*(S-K*beta), '{h beta}', (h*beta) % 1, '1/(2L),1/L', 1/(2*L), 1/L, 'delta', d/K)
# ranks and clocks
r = [i*S % K for i in range(K)]
b = [(r[i]+S)//K for i in range(K)]
# heights / profile
l = [0]*(K+1)
for i in range(K-1):
    l[i+1] = (l[i]+1) % 3 if b[i] == 2 else l[i]
l[K] = 0
F = [4 >> l[i] for i in range(K)] + [4]
e = [b[i] + l[i] - l[i+1] for i in range(K)]
assert min(e) >= 1 and sum(e) == S
# targets
H = [B]
for _ in range(K): H.append(t*H[-1]//B)
def g(rr):
    j = h*rr % K
    if j < K-2*d: return A*(K-2*d-j)//d
    return A*(j-K+2*d)*(K-2*d)//(2*d*d)
W = [H[rr]*C*(B*K*K + g(rr))//(B*B) for rr in range(K)]
def Wext(x): return W[x % K] * 2**(x//K)
D = [Wext(r[i]+S) - 3*W[r[i]] for i in range(K)]
mark = [D[i] > C//10**4 for i in range(K)]
print('marked edges', sum(mark), 'min D', min(D) >= 0)
# rational lap residues
N2 = 8*L+5; M3 = 3**L; M2 = 2**N2
res3 = [0]*K; x = 0
for step in range(K+L):
    i = (K-L+step) % K
    if step >= L: res3[i] = x
    x = (3*x+1) * pow(2, -e[i], M3) % M3
res2 = [0]*K; x = 0; inv3 = pow(3, -1, M2)
for step in range(K+N2):
    i = (K+N2-1-step) % K  # edge i: x_i from x_{i+1}
    x = (2**e[i]*x - 1) * inv3 % M2
    if step >= N2: res2[i] = x
def crt(a3, a2):
    return (a3 + M3*((a2 - a3)*pow(M3, -1, M2) % M2)) % (M3*M2)
# runs: starts are dates i with mark[i-1]
xs = [None]*K
starts = [i for i in range(K) if mark[(i-1) % K]]
for s in starts:
    P = 0; j = s
    while not mark[j % K]:
        P += e[j % K]; j += 1
    M = M3 * 2**(2*L+3+P)
    rho = crt(res3[s], res2[s]) % M
    num = W[r[s]] - F[s]*rho
    q = (2*num + F[s]*M) // (2*F[s]*M)
    x = rho + M*q
    xs[s] = x
    k = s
    while not mark[k % K]:
        y = 3*x + 1; ee = e[k % K]
        assert y % 2**ee == 0 and (y >> ee) % 2 == 1, 'not exact'
        x = y >> ee; k += 1
        if k % K != s: xs[k % K] = x
assert all(v is not None for v in xs)
assert all(v % 2 == 1 and v > 0 for v in xs)
dd = [2**e[i]*xs[(i+1) % K] - 3*xs[i] for i in range(K)]
ordinary = sum(1 for v in dd if v == 1)
assert all((v == 1) == (not mark[i]) for i, v in enumerate(dd))
# valuation check: true exponent at each stored input
assert all(((3*xs[i]+1) & -(3*xs[i]+1)).bit_length()-1 == e[i] for i in range(K))
R = [0]*K
for i in range(K): R[r[i]] = F[i]*xs[i]
Rx = R + [2*R[0], 2*R[1]]
gaps = [Rx[k+1]-Rx[k] for k in range(K+1)]
sec = [Rx[k+2]-2*Rx[k+1]+Rx[k] for k in range(K)]
runs = []; cur = 0
for i in range(2*K):
    if mark[i % K]: runs.append(cur); cur = 0
    else: cur += 1
mo = [dd[i] for i in range(K) if mark[i]]
md = 0
for v in dd: md = gcd(md, v-1)
print('minimum', min(xs))
print('min rank gap', min(gaps))
print('min second diff', min(sec))
print('smallest marked offset', min(mo))
print('common modulus', md, '= 3^L 2^(2L+3)?', md % (3**L * 2**(2*L+3)) == 0, 3**L*2**(2*L+3))
print('ordinary', ordinary, 'marked', K-ordinary, 'longest run', max(runs))
print('distinct', len(set(xs)) == K, 'max/min', max(xs)/min(xs))
# genuine L-step paths through every center, forward and inverse, with the prescribed exponents
fw = inv = 0
for i in range(K):
    x = xs[i]
    for j in range(L):
        y = 3*x+1; ee = e[(i+j) % K]
        assert ((y & -y).bit_length()-1) == ee
        x = y >> ee; fw += 1
    x = xs[i]
    for j in range(1, L+1):
        ee = e[(i-j) % K]; y = 2**ee*x - 1
        assert y % 3 == 0 and y > 0
        x = y // 3; assert x % 2 == 1; inv += 1
print('forward steps ok', fw, 'inverse steps ok', inv)
# ordinary product bound violated?
from math import log
Lam = S*log(2) - K*log(3)
print('K/(3 Lambda)', K/(3*Lam), 'vs m ~ 2^', min(xs).bit_length())
