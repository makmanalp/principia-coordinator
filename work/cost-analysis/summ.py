import json, statistics, sys
from collections import defaultdict
R = json.load(open('<repo>/work/cost-analysis/runs.json'))
what = sys.argv[1] if len(sys.argv) > 1 else 'cal'
landed = [v for v in R.values() if v['row']['outcome'] == 'landed']
other = [v for v in R.values() if v['row']['outcome'] != 'landed']
med = statistics.median
if what == 'cal':
    for grp, name in ((landed, 'landed'), (other, 'notlanded')):
        lc = sum(v['row']['cost_usd'] for v in grp); mc = sum(v['a']['cost'] for v in grp)
        out = sum(v['a']['out'] for v in grp); cw = sum(v['a']['cw'] for v in grp); cr = sum(v['a']['cr'] for v in grp)
        print(f"{name}: n={len(grp)} log ${lc:.0f} model ${mc:.0f}  out {out/mc:.0%} cw {cw/mc:.0%} cr {cr/mc:.0%}")
        rw = sum(v['a']['rw_cost'] for v in grp); print(f"  cache-rewrite events {sum(v['a']['rewrites'] for v in grp)}, excess $ {rw:.0f} ({rw/mc:.0%})")
        print(f"  med turns {med(v['a']['turns'] for v in grp)}; result bytes med {med(v['a']['result_bytes'] for v in grp):.0f}")
if what == 'cls':
    grp = landed if (len(sys.argv) < 3 or sys.argv[2] == 'landed') else other
    agg = defaultdict(lambda: [0, 0, 0.0, 0])
    for v in grp:
        for k, e in v['a']['by_cls'].items():
            for j in range(4): agg[k][j] += e[j]
    tot = sum(v['a']['cost'] for v in grp)
    print(f"total ${tot:.0f} over {len(grp)} runs; carried-cost attribution by tool class")
    for k, e in sorted(agg.items(), key=lambda x: -x[1][2])[:30]:
        print(f"{k:28} calls {e[0]:5} ({e[0]/len(grp):4.1f}/run) resKB {e[1]/1e3:8.0f} ({e[1]/max(e[0],1)/1e3:5.1f}/call) inKB {e[3]/1e3:6.0f}  carried ${e[2]:6.0f} ({e[2]/tot:4.0%})")
if what == 'runs':
    sel = sorted(landed, key=lambda v: v['row']['cost_usd'])
    pick = sel[:3] + sel[len(sel)//2-3:len(sel)//2+3] + sel[-7:]
    for v in pick:
        a = v['a']; r = v['row']; ms = a['ms']
        nck = sum(1 for c in a['checks'] if c[2].endswith('scratch')); nld = sum(1 for c in a['checks'] if c[2].endswith('land'))
        print(f"{r['worker']:13} ${r['cost_usd']:5.2f} t{a['turns']:3} peak{a['peak']//1000:4}k ctx0 {a['ctx0']//1000}k "
              f"next@{ms['next_step'][1] and ms['next_step'][1]//1000}k write@{ms['first_write'][1] and ms['first_write'][1]//1000}k "
              f"chk@{ms['first_check'][1] and ms['first_check'][1]//1000}k land@{ms['first_land'][1] and ms['first_land'][1]//1000}k "
              f"scr{nck} land{nld} cs{len(a['status'])} rw{a['rewrites']} rep{a['rep']} gaps>300:{a['gaps_gt300']} "
              f"out{a['out']/a['cost']:.0%} wKB{a['write_bytes']//1000} eKB{a['edit_bytes']//1000} srcKB{a['check_src_bytes']//1000}")
if what == 'checks':
    sel = sorted(landed, key=lambda v: -v['row']['cost_usd'])[:8]
    for v in sel:
        print(v['row']['worker'], [(c[0], c[1]//1000, c[2][11:], c[3]//1000, c[4]//1000) for c in v['a']['checks']],
              'status', [(s[0], s[1]//1000) for s in v['a']['status']][:15], 'big', v['a']['big'], 'rep', v['a']['rep_files'][:5])
if what == 'corr':
    import math
    def corr(x, y):
        mx, my = sum(x)/len(x), sum(y)/len(y)
        return sum((a-mx)*(b-my) for a, b in zip(x, y)) / math.sqrt(sum((a-mx)**2 for a in x) * sum((b-my)**2 for b in y))
    c = [v['row']['cost_usd'] for v in landed]
    for f in ('turns', 'peak', 'rewrites', 'rep', 'ctx0', 'write_bytes', 'check_src_bytes'):
        print(f, round(corr([v['a'][f] for v in landed], c), 2))
    nchk = [len(v['a']['checks']) for v in landed]; print('n checks', round(corr(nchk, c), 2), 'median', med(nchk))
    ncs = [len(v['a']['status']) for v in landed]; print('n check_status', round(corr(ncs, c), 2), 'median', med(ncs), 'sum', sum(ncs))
    m = [v['a']['ms']['first_check'][1] or 0 for v in landed]; print('ctx at first check median', med(m))
    m = [v['a']['ms']['next_step'][1] or 0 for v in landed]; print('ctx at next_step median', med(m))
    m = [v['a']['ms']['first_check'][0] or 0 for v in landed]; print('turn of first check median', med(m))
    # cost split: before first check vs after
    print('ctx0 median', med(v['a']['ctx0'] for v in landed))
