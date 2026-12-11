import sys, time, json
sys.path.insert(0, '<repo>/work/doofus6')
from hop import *
words = [(0, 8), (18, 32), (10, 64), (90, 128), (186, 256), (14, 16), (61, 256), (3, 4)]
comp = [r for r in range(256) if not any(r % m == a for a, m in words)]
def check_lead(r, M, lead):
    t, S, C, rho, mod, orient, k, a, ca, cb = lead
    r2, M2 = r + M * rho, M * mod
    Ha, Hb = HS * M2, H0 + HS * r2
    X = fwd(Ha, Hb); Y = fwd(9 * Ha, 9 * Hb - 1)
    src, oth = (X, Y) if orient == 'direct' else (Y, X)
    ca2, cb2 = ca * mod, cb + ca * rho
    C1 = fwd(ca2, cb2)
    assert C1[a] == src[k], 'first arm'
    assert cb2 % S == C and ca2 % S == 0
    if not (ca2 <= Ha and cb2 < Hb): return None
    if t == 'F' and not (ca2 * 2**30 <= Ha and cb2 * 2**30 < Hb): return None
    d = {f: i for i, f in reversed(list(enumerate(oth)))}
    for j, z in enumerate(fwd(9 * ca2, 9 * cb2 - 1)):
        if z in d: return (r2, M2, t, S, C, orient, k, a, d[z], j, ca2, cb2, merged(r2, M2))
    return None
out = []; n = 0
for r in comp:
    hits, leads = search(r, 256)
    for l in leads:
        n += 1
        res = check_lead(r, 256, l)
        if res: out.append(res); print('FOUND', res, flush=True)
print('leads', n, 'found', len(out))
json.dump(out, open('found_d8.json', 'w'))
