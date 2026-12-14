"""Shield on the depth class C_k = {82 + 288*2^k*t}: rows as (t0, stride) in the parameter t.
Uses Dingus56's generator (work/shield-screen/member.py). Exact integers. Usage: depth.py k [k ...]"""
import sys, json, time
sys.path.insert(0, 'work/shield-screen')
import member
from apset import v

def rows(k):
    step = 288 * 2**k
    S, complete = member.shield_on((82, step))
    S = S.prune()
    out = []
    for r, m in sorted(S.items()):
        assert (r - 82) % step == 0 and m % step == 0
        out.append(((r - 82) // step, m // step))
    return out, complete

if __name__ == '__main__':
    res = {}
    for k in map(int, sys.argv[1:]):
        t0 = time.time()
        rs, complete = rows(k)
        odd = [x for x in rs if x[0] % 2 == 1 and x[1] % 2 == 0]
        even = [x for x in rs if x[0] % 2 == 0 and x[1] % 2 == 0]
        mixed = [x for x in rs if x[1] % 2 == 1]
        print(f'k={k} rows={len(rs)} complete={complete} t-odd={len(odd)} t-even={len(even)} stride-odd={len(mixed)} time={time.time()-t0:.1f}s', flush=True)
        res[k] = rs
        if len(rs) <= 40:
            for t, s in rs: print('   ', t, s, f'= 2^{v(s,2)} 3^{v(s,3)}', 'v2(t)=%d' % (v(t, 2) if t else -1))
        json.dump({'k': k, 'complete': complete, 'rows': rs}, open(f'work/depth-law/out_depth{k}.json', 'w'))
