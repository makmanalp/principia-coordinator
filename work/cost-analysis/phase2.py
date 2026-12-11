import json, statistics
from collections import Counter, defaultdict
R = json.load(open('<repo>/work/cost-analysis/runs.json'))
med = statistics.median
L=[v for v in R.values() if v['row']['outcome']=='landed']
after_land=[]; rw_gap=Counter(); rw_prev=Counter(); after_land_turns=[]; rw_after_land=[]
tool_in=defaultdict(float)
for v in L:
    S=v['a']['series']; fl=None
    for i,s in enumerate(S):
        if fl is None and 'lean_check:land' in s[4]: fl=i
        if i>2 and s[3]>30000:
            g=s[7]; rw_gap['<270' if g<270 else '270-300' if g<=300 else '300-600' if g<=600 else '600-1800' if g<1800 else '>1800']+=1
            prev=S[i-1][4]; rw_prev[','.join(sorted(set(prev)))[:40]]+=1
    if fl is not None:
        after_land.append(sum(s[1] for s in S[fl:])); after_land_turns.append(len(S)-fl)
        rw_after_land.append(sum(1 for s in S[fl:] if s[3]>30000))
    for s in S:
        for k in s[4]: pass
print('cost from 1st land submit to end: median $%.2f, total $%.0f of $%.0f; turns median %d; rewrites after land total %d'%(med(after_land),sum(after_land),sum(v['a']['cost'] for v in L),med(after_land_turns),sum(rw_after_land)))
print('gap before rewrite turn', dict(rw_gap))
print('tools in turn preceding rewrite', rw_prev.most_common(8))
# output tok split: tool inputs bytes vs rest
o=sum(sum(s[2] for s in v['a']['series']) for v in L); ib=sum(sum(s[6] for s in v['a']['series']) for v in L)/3.6
print('output tok total %d, tool-input tok est %d (%.0f%%)'%(o,ib,100*ib/o))
cs=sum(v['a']['check_src_bytes'] for v in L)/3.6; wb=sum(v['a']['write_bytes']+v['a']['edit_bytes'] for v in L)/3.6
print('lean_check source tok %d (%.0f%% of output), Write/Edit tok %d (%.0f%%)'%(cs,100*cs/o,wb,100*wb/o))
# by date: rewrites per run before and after 2026-12-09T20
for lab,f in (('early',lambda r:r['start']<'2026-12-10'),('dec10',lambda r:r['start']>='2026-12-10')):
    g=[v for v in L if f(v['row'])]
    if g: print(lab,len(g),'med cost',med(v['row']['cost_usd'] for v in g),'rewrites/run %.1f'%(sum(v['a']['rewrites'] for v in g)/len(g)),'rw$ %.0f%%'%(100*sum(v['a']['rw_cost'] for v in g)/sum(v['a']['cost'] for v in g)), 'med peak',med(v['a']['peak'] for v in g),'med out',med(sum(s[2] for s in v['a']['series']) for v in g))
