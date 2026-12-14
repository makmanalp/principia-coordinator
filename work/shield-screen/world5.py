"""Control 1 (world transfer), 3x+5: T5(n) = n/2 or (3n+5)/2, callers b' = 5 mod 9 with arms b' and 9b'-5.
Forced-step identities transfer by n -> 5n, and as residue classes to every b' = 5c (mod m).  The transferred
screen is Shield_5 = {b' : b'/5 mod N in Shield classes}.  Q_5 fails at b' when b' and 9b'-5 end in different cycles."""
import sys, json, random, time
sys.path.insert(0, 'work/shield-screen')
from member import *
CYC = {}
for m0 in (1, 5, 19, 23, 187, 347):
    n = m0
    while n not in CYC:
        CYC[n] = m0; n = n // 2 if n % 2 == 0 else (3 * n + 5) // 2
def cyc(n):
    while n not in CYC:
        n = n // 2 if n % 2 == 0 else (3 * n + 5) // 2
    return CYC[n]
def fails(b): return cyc(b) != cyc(9 * b - 5)
N = 2**160 * 3**80
INV5 = pow(5, -1, N)
def screen5(b):               # is b' in the transferred Shield class set?
    c = (b * INV5) % N + N
    return shield(c, 6)
random.seed(5)
out = {}
# (i) uniform sample of world-5 height-one callers b' = 410 mod 576
n1 = int(sys.argv[1]); f1 = s1 = fs1 = 0
for _ in range(n1):
    b = 410 + 576 * random.randrange(2**60)
    f = fails(b); s = bool(screen5(b)); f1 += f; s1 += s; fs1 += f and s
out['uniform'] = {'N': n1, 'fail': f1, 'in_screen': s1, 'both': fs1}
print('uniform H1_5 sample', out['uniform'], flush=True)
# (ii) points of the transferred screen: DirectImages rays and Edge pairs with a CheapSix caller
pts = []
for c0, s in DIRECT:
    for j in range(40): pts.append(((5 * c0) % s + s * j, 'direct'))
pairs = [(g1, g0, f0, f1x) for g1, d in EDGE.items() for res, lst in d.items() for g0, f0, f1x, ctor, i in lst if g0 % 576 == 82]
n2 = int(sys.argv[2]); tries = 0
while len(pts) < 44 * 40 + n2 and tries < 10**6:
    tries += 1
    g1, g0, f0, f1x = random.choice(pairs)
    ap = random.choice(CHEAP_ITEMS)
    tc = preimage(f0, f1x, ap)
    if tc is None: continue
    c, m = image(g0, g1, tc)
    if not RS.has_point(c): continue
    pts.append(((5 * c) % m + m * random.randrange(2**20), 'edge'))
res = {'direct': [0, 0], 'edge': [0, 0]}; small = []
for b, kind in pts:
    assert b % 576 == 410 and screen5(b), (b, kind)
    f = fails(b); res[kind][0] += 1; res[kind][1] += f
    if f: small.append(b)
out['screen_points'] = res
small.sort()
out['smallest_failures_in_screen'] = [[b, cyc(b), cyc(9 * b - 5)] for b in small[:8]]
print('points of the transferred screen [count, failures]', res)
print('smallest failures inside the screen (b, cycle of b, cycle of 9b-5):', out['smallest_failures_in_screen'])
# (iii) same test in world 1 on the same shapes (must give 0 failures: everything reaches 1 in range)
json.dump(out, open('work/shield-screen/out_world5.json', 'w'), indent=1)
