import json, statistics, sys
from collections import defaultdict
R = json.load(open('<repo>/work/cost-analysis/runs.json'))
med = statistics.median
WAIT = {'Bash:sleep','do:check_status','Bash:waitland','Monitor','TaskStop','Bash:curl'}
def phase_of(cls, seen_check, seen_write):
    pass
for outcome in ('landed','other'):
    grp=[v for v in R.values() if (v['row']['outcome']=='landed')==(outcome=='landed')]
    P=defaultdict(float); Pn=defaultdict(int); out_tok=[]; grow=[]; res_tok=[]; in_tok=[]
    wait_turns=[]; wait_cost=[]
    for v in grp:
        S=v['a']['series']; first_chk=None
        for i,(ctx,c,o,cw,cls,rb,ib,gap) in enumerate(S):
            if first_chk is None and any(k.startswith('lean_check') for k in cls): first_chk=i
        wt=0; wc=0
        for i,(ctx,c,o,cw,cls,rb,ib,gap) in enumerate(S):
            iswait = cls and all(k in WAIT for k in cls) and first_chk is not None and i>first_chk
            if first_chk is None or i<first_chk: ph='1 setup+draft (before 1st check)'
            elif iswait: ph='3 waiting/polling turns'
            else: ph='2 after 1st check: fix/land/finish'
            P[ph]+=c; Pn[ph]+=1
            if iswait: wt+=1; wc+=c
        wait_turns.append(wt); wait_cost.append(wc)
        out_tok.append(sum(s[2] for s in S)); grow.append(max(s[0] for s in S)-S[0][0])
        res_tok.append(sum(s[5] for s in S)/3.6); in_tok.append(sum(s[6] for s in S)/3.6)
    tot=sum(P.values())
    print(outcome, len(grp), f"${tot:.0f}")
    for k in sorted(P): print(f"   {k:40} ${P[k]:6.0f} {P[k]/tot:4.0%} turns {Pn[k]/len(grp):5.1f}/run")
    print(f"   median: output tok {med(out_tok):.0f}, ctx growth {med(grow):.0f}, result tok {med(res_tok):.0f}, tool-input tok {med(in_tok):.0f}; wait turns {med(wait_turns)}, wait $ {med(wait_cost):.2f}")
