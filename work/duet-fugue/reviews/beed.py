"""Replay of n-beed20d7ef sec. 6 from its recipe (own code). Shortcut odd map x -> (3x+1)/2^e."""
import random, math, sys
q, p = 15601, 24727
K, S = 2*q, 2*p
L = 6
f = [-((-i*p)//q) for i in range(K+1)]                 # ceil(i*sigma), sigma = p/q
inc1 = [f[i+1]-f[i] == 1 for i in range(q)]           # increment at site i (circle of q sites)
pairs = [i for i in range(q) if inc1[i]]              # pair (i, i+1 mod q)
paired = set()
for i in pairs: paired.add(i); paired.add((i+1) % q)
assert len(paired) == 2*len(pairs), 'overlapping pairs'
rng = random.Random(20261231)
v = [None]*q
VAR = sys.argv[1] if len(sys.argv) > 1 else 'A'
singles = [i for i in range(q) if i not in paired]
if VAR == 'A':
    for i in pairs:
        a, b = rng.choice(((0, 0), (0, 1), (1, 1))); v[i], v[(i+1) % q] = a, b
    for i in singles: v[i] = rng.randrange(2)
elif VAR == 'B':   # interleaved by first site
    ps = set(pairs)
    for i in range(q):
        if i in ps:
            a, b = rng.choice(((0, 0), (0, 1), (1, 1))); v[i], v[(i+1) % q] = a, b
        elif i not in paired: v[i] = rng.randrange(2)
elif VAR == 'C':   # wrap pair first
    order = sorted(pairs, key=lambda i: -1 if i == q-1 else i)
    for i in order:
        a, b = rng.choice(((0, 0), (0, 1), (1, 1))); v[i], v[(i+1) % q] = a, b
    for i in singles: v[i] = rng.randrange(2)
flips = rng.sample(singles, 176)
vv = v + v
d = vv[:]
for s in flips: d[s+q] ^= 1
def lift(bits):
    return [f[i] + bits[i % K] - bits[0] for i in range(K+1)]
tv, td = lift(vv), lift(d)
ev = [tv[i+1]-tv[i] for i in range(K)]; ed = [td[i+1]-td[i] for i in range(K)]
assert set(ed) <= {1, 2, 3} and tv[K] == S and td[K] == S
def lap(e, m):
    t = [0]
    for j in range(m): t.append(t[-1] + e[j])
    D = 2**t[m] - 3**m
    N = sum(3**(m-1-j) * 2**t[j] for j in range(m))
    Ns = [N]
    for j in range(m-1):
        x = 3*Ns[-1] + D
        assert x % (2**e[j]) == 0
        Ns.append(x >> e[j])
    return Ns, D
Nz, Dz = lap(ev, q)                 # reference, period q
zfl = [Nz[i % q] // Dz for i in range(K)]
def tt(i): return td[i % K] + S*(i//K)
short = [i for i in range(K) if tt(i+q) - tt(i) - p < 0]
print('shortfalls at half-turn:', len(short), 'singles', len(singles), 'pairs', len(pairs))
altered = set(j for j in range(K) if ed[j] != ev[j])  # edge j -> j+1
X = [None]*K; used = set()
i = 0
def try_piece(i, n):
    mfw = n-1+L
    E = 0; C = 0
    for j in range(mfw):
        C = 3*C + 2**E; E += ed[(i+j) % K]
    m2 = 2**(1+E)
    r2 = ((2**E - C) * pow(3**mfw, -1, m2)) % m2
    M = 3**L * m2
    r = None
    for k in range(3**L):
        xx = r2 + m2*k; ok = True
        for j in range(1, L+1):
            y = 2**ed[(i-j) % K] * xx - 1
            if y % 3: ok = False; break
            xx = y // 3
        if ok: r = (r2 + m2*k) % M; break
    zi = zfl[i]
    base = zi - ((zi - r) % M)
    if (zi - base) * 2 >= M: base += M
    for off in [0] + [s*o for o in range(1, 12) for s in (1, -1)]:
        x0 = base + off*M
        if x0 <= 0: continue
        vals = [x0]
        for j in range(n-1):
            vals.append((3*vals[-1] + 1) >> ed[(i+j) % K])
        if len(set(vals)) < n or any(x in used for x in vals): continue
        if any(12*abs(vals[j] - zfl[i+j]) > zfl[i+j] for j in range(n)): continue
        return vals
    return None
NS = []
while i < K:
    chosen = None
    for n in (4, 3, 2, 1):
        if i + n > K or any(j in altered for j in range(i, i+n-1)): continue
        chosen = try_piece(i, n)
        if chosen: break
    if chosen is None: raise SystemExit('FAIL at %d' % i)
    NS.append(len(chosen))
    for j, x in enumerate(chosen): X[i+j] = x; used.add(x)
    i += len(chosen)
print('pieces', len(NS), {k: NS.count(k) for k in (1,2,3,4)})
false = sum(1 for i in range(K) if 2**ed[i] * X[(i+1) % K] != 3*X[i] + 1)
print('range', min(X), max(X), '| distinct', len(set(X)) == K, '| false joins', false)
# half-turn costs
def cost(vals):
    w = [1.0/(x*x) for x in vals]
    return sum(w[i] for i in short)/sum(w), len(short)
print('half-turn cost, integer list:', cost(X))
Nd, Dd = lap(ed, K)
print('half-turn cost, exact altered lap:', cost([n/Dd for n in Nd]))
def E_at(i, F): return sum(ed[(i+j) % K] for j in range(F))
passes = sum(1 for i in range(K) if (X[(i+q) % K] - X[i]) % (3**L * 2**(1 + max(E_at(i, L), E_at(i+q, L)))) == 0)
rat = [X[(i+q) % K] / X[i] for i in range(K)]
genuine = True
for i in range(K):
    x = X[i]
    for j in range(L):                      # forward L exact valuations from X_i, odd end
        y = 3*x + 1; e = ed[(i+j) % K]
        if y % 2**e or (y >> e) % 2 == 0: genuine = False; break
        x = y >> e
    x = X[i]
    for j in range(1, L+1):
        y = 2**ed[(i-j) % K] * x - 1
        if y % 3: genuine = False; break
        x = y // 3
print('joint modulus passes', passes, '| X_{i+q}/X_i in [%.4f, %.4f]' % (min(rat), max(rat)), '| all odd, 3-free:', all(x % 2 and x % 3 for x in X), '| genuine L-past and L-future at every i:', genuine)
