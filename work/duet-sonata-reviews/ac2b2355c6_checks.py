# Sanity checks for parts XIV and XVII of M. Hart's "Prime sampling of orbit labels" (n-ac2b2355c6). Own code (Sonata), stdlib.
import math, cmath, random
random.seed(7)
log2 = math.log2
# 1. smooth excess: phi(w) = w log(1 + z/w) increasing, concave, subadditive; |phi(f) - phi(g)| <= phi(|f - g|)
bad = 0
for _ in range(200000):
    z = 10**random.uniform(-3, 3); f = 10**random.uniform(-4, 2); g = 10**random.uniform(-4, 2)
    phi = lambda w: w*log2(1 + z/w) if w > 0 else 0.0
    if abs(phi(f) - phi(g)) > phi(abs(f - g)) + 1e-12: bad += 1
    if phi(f + g) > phi(f) + phi(g) + 1e-12: bad += 1
print("1. subadditivity and continuity bound for w log(1 + z/w): violations", bad)
# 2. splitting: parent - baseline in [0, P H(B/P)], baseline - child in [0, P (log q - H(A/P))]
bad = 0
for _ in range(200000):
    q = random.choice((2, 3)); z = 10**random.uniform(-3, 3)
    B = [random.random()**3 for _ in range(q)]; P = sum(B)
    A = [random.random()**3 for _ in range(q)]; s = sum(A); A = [a*P/s for a in A]
    H = lambda v: -sum(x/P*log2(x/P) for x in v if x > 0)
    base = P*log2(1 + z/P)
    par = sum(b*log2(1 + z/b) for b in B); ch = sum(a*log2(1 + z/(q*a)) for a in A)
    if not (-1e-12 <= par - base <= P*H(B) + 1e-12): bad += 1
    if not (-1e-12 <= base - ch <= P*(log2(q) - H(A)) + 1e-12): bad += 1
print("2. splitting bounds for the smooth functional: violations", bad)
# 3. cot sum: (1/n) sum_{m=1}^{n-1} cot(pi m/n) e(jm/n) = i (1 - 2j/n); by hand n = 4, j = 1: (1/4)(cot(pi/4) i + 0 + cot(3pi/4)(-i)) = i/2
worst = 0
for n in (4, 7, 30, 101):
    for j in range(1, n):
        s = sum(1/math.tan(math.pi*m/n)*cmath.exp(2j*math.pi*j*m/n) for m in range(1, n))/n
        worst = max(worst, abs(s - 1j*(1 - 2*j/n)))
print("3. multiplier of the cotangent operator: largest error", worst)
# 4. cot identity c_ab c_ac = (c_ab - c_ac) c_bc - 1
worst = 0
for _ in range(10000):
    n = random.randint(5, 60); a, b, c = random.sample(range(n), 3)
    ct = lambda x, y: 1/math.tan(math.pi*(y - x)/n)
    worst = max(worst, abs(ct(a, b)*ct(a, c) - ((ct(a, b) - ct(a, c))*ct(b, c) - 1))/(1 + abs(ct(a, b)*ct(a, c))))
print("4. cotangent product identity: largest relative error", worst)
# 5. random signs: E q^2 <= 3 p^2 exactly, E|sum eps c|^4 = 2 p^2 + |sum c^2|^2 - 2 sum |c|^4
worst = -9
for _ in range(300):
    m = random.randint(1, 7); c = [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(m)]
    p = sum(abs(x)**2 for x in c); e4 = 0
    for mask in range(2**m):
        e4 += abs(sum(x if mask >> i & 1 else -x for i, x in enumerate(c)))**4
    e4 /= 2**m
    assert abs(e4 - (2*p*p + abs(sum(x*x for x in c))**2 - 2*sum(abs(x)**4 for x in c))) < 1e-8*(1 + e4)
    worst = max(worst, e4/(p*p))
print("5. fourth moment under random signs: largest E q^2 / p^2 =", round(worst, 4), "(bound 3)")
# 6. Vaughan identity with U = V: Lambda = L<=U + mu<=U * log - mu<=U * L<=U * 1 + mu>U * (1 * L>U), n <= 3000, U = 13
Nmax, U = 3000, 13
mu = [1]*(Nmax + 1); lam = [0.0]*(Nmax + 1); isp = [True]*(Nmax + 1)
for p in range(2, Nmax + 1):
    if isp[p]:
        for k in range(2*p, Nmax + 1, p): isp[k] = False
        for k in range(p, Nmax + 1, p): mu[k] = -mu[k]
        for k in range(p*p, Nmax + 1, p*p): mu[k] = 0
        pk = p
        while pk <= Nmax: lam[pk] = math.log(p); pk *= p
worst = 0
for n in range(1, Nmax + 1):
    divs = [d for d in range(1, n + 1) if n % d == 0]
    t2 = sum(mu[d]*math.log(n//d) for d in divs if d <= U)
    t3 = sum(mu[d]*lam[e] for d in divs if d <= U for e in divs if e <= U and (n//d) % e == 0)
    t4 = sum(mu[m]*sum(lam[d] for d in divs if d > U and (n//m) % d == 0) for m in divs if m > U)
    worst = max(worst, abs((lam[n] if n <= U else 0) + t2 - t3 + t4 - lam[n]))
print("6. Vaughan identity, n <= 3000, U = 13: largest error", worst)
# 7. exponents of part XVII
print("7. Q^3 U^2 = N^%.4f, Q^2 N^.8 = N^%.3f, D = N^.935 ; Q^2 T0 = N^%.2f < N^(1/3) ; D Q / N = N^%.3f ; (26): N^-.03 from both terms" % (3*.06 + 2/3, 2*.06 + .8, 2*.06 + .2, .935 + .06 - 1))
