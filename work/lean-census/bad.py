import sys, os, json
sys.path.insert(0, '<repo>/work/kolpakov-b16')
from b16lib import *
from math import gcd
H = header(); N = nodes(); S = Selector()
def pull(a, d, T):
    rT, MT = T; g = gcd(MT, d)
    if a % g != rT % g: return None
    Mg = MT // g
    # need r with In T (a + d r): solve
    for_r = None
    w = ((rT - a) // g * pow(d // g, -1, Mg)) % Mg if Mg > 1 else 0
    assert (a + d * w) % MT == rT % MT
    return (w, Mg)
def badlists(target):
    bad = []
    for i, n in enumerate(N):
        acc = set()
        claims = [H[j] for j in n['deps']]
        for (g, j, back, prior) in n['edges']:
            if prior is None:
                p = pull(g[0], g[1], target)
                if p: acc.add(p)
            else:
                if all(not bad[jj] for jj in n['deps']): continue
                d = claims[prior]; (dc, ds), dfee = d
                off = (g[0] - dc) // ds; st = g[1] // ds
                for jj in n['deps']:
                    if H[jj] == d:
                        for r in bad[jj]:
                            p = pull(off, st, r)
                            if p: acc.add(p)
        bad.append(sorted(acc))
    return bad
if __name__ == '__main__':
    T = (int(sys.argv[1]), int(sys.argv[2]))
    bad = badlists(T)
    nz = {i: b for i, b in enumerate(bad) if b}
    print(len(nz), 'nodes with bad rays,', sum(len(b) for b in nz.values()), 'rays')
    for i, b in nz.items(): print(i, b)
    json.dump({str(i): b for i, b in nz.items()}, open(sys.argv[3], 'w'))
