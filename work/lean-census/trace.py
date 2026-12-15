import sys, json
sys.path.insert(0, '<repo>/work/kolpakov-b16')
import b16lib as L
S = L.Selector()
sel = json.load(open('<repo>/work/kolpakov-b16/selected.json'))
def trace(k, a, m):
    """follow take k on u=a+m*w; requires every split modulus | m. returns list of segments."""
    tr, n, segs = S.tree[k], S.root[k], []
    depth = 0
    while True:
        if tr[0] == '.leaf':
            o, s = S._param(S.H[tr[1]], n)
            segs.append(('leaf', k, tr[1], n, a, m, depth, o + s*a, s*m)); return segs
        if tr[0] == '.prior':
            i = tr[1]; d = S.root[S.prior[k][i]]; o, s = S._param(d, n)
            segs.append(('prior', k, i, n, a, m, depth, S.choice[k][i], o + s*a, s*m))
            k = S.choice[k][i]; tr, n = S.tree[k], S.root[k]; a, m = o + s*a, s*m; depth = 0; continue
        q = 2 if tr[0] == '.two' else 3
        assert m % q == 0, ('split', k, depth, a, m)
        e = a % q; (c, s), fee = n
        n = ((c + s*e, s*q), fee); tr = tr[1+e]; a //= q; m //= q; depth += 1
for x in sel:
    r, M = x['chart']
    print(x['node'], (r, M), 'param', x['param'])
    for sg in trace(46, r, M): print('   ', sg[:3], 'a,m=', sg[4:6], 'depth', sg[6], sg[7:])
    # pointwise check
    for w in range(50):
        z = S.pick(r + M*w); 
        o, s = x['param']; assert z == (x['node'], o + s*w), (z, w)
