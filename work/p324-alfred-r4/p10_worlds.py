"""3x+d control for n-3eb3195778 (Pandoro324). For real cycles of T_d(x)=(3x+d)/2^v (x odd, d∤x):
for every lag q and start i with an aligned match t_{i+q+j}-t_{i+j}=p (j=0..L, L>=1):
  (3) |x_{i+q}-x_i| >= 2^(U+1)              -- integrality spacing, must hold in every world
  (2g) |x_{i+q}-x_i| <= max(x_i,x_{i+q})*(|r| ln2/K + Lam), r=qS-pK  -- d-free form, must hold
  d=1 reading: the same word's d=1 lap is x/d; count matches where |dx|/d < 2^(U+1) (d=1 argument would exclude)."""
from math import log, gcd

def cycles(d, xmax, steps=4000):
    found = {}
    for x0 in range(1, xmax, 2):
        if x0 % d == 0: continue
        x = x0
        seen = []
        for _ in range(steps):
            seen.append(x)
            y = 3 * x + d; v = (y & -y).bit_length() - 1; x = y >> v
            if x > 10**30: break
            if x in seen:
                cyc = seen[seen.index(x):]
                found[min(cyc)] = cyc
                break
            if x < x0: break
    return found

def check(d, cyc):
    m = cyc.index(min(cyc)); cyc = cyc[m:] + cyc[:m]
    K = len(cyc)
    g = []
    for x in cyc:
        y = 3 * x + d; g.append((y & -y).bit_length() - 1)
    S = sum(g)
    t = [sum(g[:i]) for i in range(K)]
    T = lambda i: t[i % K] + S * (i // K)
    X = lambda i: cyc[i % K]
    Lam = S * log(2) - K * log(3)
    n3 = n2g = nm = n1ex = 0
    wit = None
    for q in range(1, K):
        for i in range(K):
            p = T(i + q) - T(i)
            L = 0
            while L < K and T(i + q + L + 1) - T(i + L + 1) == p: L += 1
            if L < 1: continue
            nm += 1
            U = T(i + L) - T(i)
            dx = abs(X(i + q) - X(i))
            if dx < 2**(U + 1): n3 += 1
            r = q * S - p * K
            if dx > max(X(i), X(i + q)) * (abs(r) * log(2) / K + Lam) * (1 + 1e-12): n2g += 1
            if dx < d * 2**(U + 1):
                n1ex += 1
                if wit is None: wit = (q, i, p, L, U, dx)
    return K, S, gcd(S, K), min(cyc), nm, n3, n2g, n1ex, wit

for d, xmax in [(5, 2000), (29, 4000), (47, 4000), (1091, 120000)]:
    cs = cycles(d, xmax)
    for mn, cyc in sorted(cs.items()):
        K, S, gg, mn, nm, n3, n2g, n1ex, wit = check(d, cyc)
        print(f"d={d} min={mn} K={K} S={S} gcd={gg}: matches={nm}, (3) fails={n3}, (2g) fails={n2g}, "
              f"d=1 reading would exclude at {n1ex} (|dx|/d < 2^(U+1)); first: q,i,p,L,U,|dx|={wit}")

# near-template test and bound (1) for the (27,17) cycles of T_5
print("\nT_5 cycles at (S,K)=(27,17): near-template rotations and bound (1)")
S, K = 27, 17
a = [(i * S) // K for i in range(K)]
Lam = S * log(2) - K * log(3)
from math import exp
up1 = 4 * K / (3 * (1 - exp(-Lam)))
for mn in (187, 347):
    cyc = cycles(5, 400)[mn]
    g = [((3 * x + 5) & -(3 * x + 5)).bit_length() - 1 for x in cyc]
    near = []
    for rot in range(K):
        gg = g[rot:] + g[:rot]
        t = [sum(gg[:i]) for i in range(K)]
        for sh in range(-3, 4):
            if all(0 <= a[i] - (t[i] + sh) <= 1 for i in range(K)): near.append((rot, sh))
    print(f"  min {mn}: gaps {''.join(map(str,g))}, max x {max(cyc)}, d=1 bound(1) {up1:.1f}, 5*bound {5*up1:.1f}, near-template rotations {near}")
    # q=12,p=19 matches of length >=4 (the d=1 contradiction threshold at this size)
    t = [sum(g[:i]) for i in range(K)]
    T = lambda i: t[i % K] + S * (i // K)
    for i in range(K):
        L = -1
        while L < K and T(i + 12 + L + 1) - T(i + L + 1) == 19: L += 1
        if L >= 1:
            U = T(i + L) - T(i); dx = abs(cyc[(i + 12) % K] - cyc[i])
            print(f"     q=12 start {i}: L={L} U={U} |dx|={dx} 2^(U+1)={2**(U+1)} d=1 bound(2)~{4*K*(1+Lam)/(3*Lam)*(log(2)/K+Lam):.1f}")
