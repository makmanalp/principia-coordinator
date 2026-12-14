#!/usr/bin/env python3 -I
"""Sections G and H, appended to DATA.md (run after analyze.py). Stdlib only."""
import json, statistics as st, collections
ROOT='<repo>/'
rows=[json.loads(l) for l in open(ROOT+'log/workers.jsonl')]
TT=json.load(open('turns.json'))
byid={}
for r in rows:
    a=r['agent_id']
    if a not in byid or r['cost_usd']>=byid[a]['cost_usd']: byid[a]=r
R=[r for r in byid.values() if r['worker']!='Sorbet49']
M={'claude-opus-5-5':'Opus','claude-fable-5-2':'Fable','claude-sonnet-5-5':'Sonnet'}
CW={'Opus':4.99,'Fable':10.0,'Sonnet':2.53}   # fitted $/M cache_write (section D, estimate)
for r in R: r['model']=M.get(r['models'][0],'?'); r['cls']=r.get('class') or 'unclassed'; r['day']=r['start'][:10]
L=[]
def P(s=''): L.append(s)
def table(h,rws):
    P('| '+' | '.join(h)+' |'); P('|'+'---|'*len(h))
    for r in rws: P('| '+' | '.join(str(x) for x in r)+' |')
    P()
def med(x): return st.median(x) if x else 0
P(); P('## G. Cache misses (ESTIMATE: from per-turn usage, deduped by message id)'); P()
FR,MINW=0.5,8000
P(f'Definition: a MISS turn is any non-first turn with cache_creation >= {FR:.0%} of that turn\'s context (input+cache_read+cache_creation) and >= {MINW:,} tokens, i.e. most of the prefix was rewritten. First turns are counted separately as unavoidable. All other turns are "incremental growth". $ = tokens x fitted cache_write rate (Opus ${CW["Opus"]}/M, Fable ${CW["Fable"]}/M, Sonnet ${CW["Sonnet"]}/M). Idle gap = timestamp difference to the previous assistant turn (includes generation and tool time). Whether the cache TTL is 5 min or 1 h in this setup is not known from the data; both buckets reported.'); P()
acc=collections.defaultdict(lambda: collections.Counter())
gapb=collections.Counter(); gapn=collections.Counter(); cause=collections.Counter(); causeN=collections.Counter()
mt=collections.defaultdict(list)
tot_t=0
for r in R:
    T=TT.get(r['agent_id']);
    if not T: continue
    m=r['model']; rate=CW[m]/1e6
    for i,(gap,ctx,cc,cr,fl) in enumerate(T):
        tot_t+=1
        if i==0: acc[m]['first_tok']+=cc; acc[m]['first_n']+=1; continue
        miss= cc>=FR*ctx and cc>=MINW
        g='gap>60min' if (gap or 0)>3600 else 'gap 5-60min' if (gap or 0)>300 else 'gap<=5min'
        gapn[g]+=1
        fl_=set(fl)
        c=('background-task notification' if 'notif' in fl_ else 'user message / SendMessage resume' if 'usermsg' in fl_ else 'build wait (p wait / lean_check)' if fl_&{'wait','lean_check'} else 'after bg-start' if 'bg_start' in fl_ else 'none of these')
        causeN[c]+=1
        if miss:
            acc[m]['miss_tok']+=cc; acc[m]['miss_n']+=1; gapb[g]+=1; cause[c]+=1
            acc[m]['miss_cr_lost']+=ctx-cc  # context that would have been read cheaply
            mt[r['cls']].append(cc*rate)
        else: acc[m]['inc_tok']+=cc; acc[m]['inc_n']+=1
    acc[m]['runs']+=1
def usd(m,k): return acc[m][k]*CW[m]/1e6
ms=[m for m in ('Opus','Fable','Sonnet') if acc[m]['runs']]
P('### G1. Miss turns and estimated $ of the cache_write they paid for'); P()
rows1=[]
for m in ms+['ALL']:
    ks=ms if m=='ALL' else [m]
    n=sum(acc[k]['miss_n'] for k in ks); mu=sum(usd(k,'miss_tok') for k in ks)
    fu=sum(usd(k,'first_tok') for k in ks); iu=sum(usd(k,'inc_tok') for k in ks)
    tu=mu+fu+iu
    rows1.append([m,sum(acc[k]['runs'] for k in ks),sum(acc[k]['first_n']+acc[k]['miss_n']+acc[k]['inc_n'] for k in ks),n,f"{sum(acc[k]['miss_tok'] for k in ks)/1e6:.1f}M",f'{mu:.0f}',f'{fu:.0f}',f'{iu:.0f}',f'{tu:.0f}',f'{mu/tu*100:.0f}%',f'{fu/tu*100:.0f}%',f'{iu/tu*100:.0f}%'])
table(['model','runs','turns','miss turns','miss cache_write tok','miss $','first-turn $','incremental $','total cw $ (turn-sum)','miss share','first share','incr share'],rows1)
tot_rows_cw=sum(r['cache_write']*CW[r['model']]/1e6 for r in R)
P(f'Cross-check: logged cache_write tokens x same rates = ${tot_rows_cw:.0f} (turn-sum above should be within a few % of it; difference = turns without usage / deduping). Total spend ${sum(r["cost_usd"] for r in R):,.0f}, so miss $ is {sum(usd(k,"miss_tok") for k in ms)/sum(r["cost_usd"] for r in R)*100:.1f}% of all spend (estimate). Had the same miss tokens been cache reads instead of writes, they would have cost about ${sum(acc[k]["miss_tok"]*({"Opus":.2,"Fable":.2,"Sonnet":.1}[k])/1e6 for k in ms):.0f} at the fitted read rates (estimate).'); P()
P('### G2. Miss turns by idle gap before the turn'); P()
nt=sum(gapn.values())
table(['gap before turn','all non-first turns','miss turns','miss rate','share of misses'],[[g,gapn[g],gapb[g],f'{gapb[g]/max(1,gapn[g])*100:.1f}%',f'{gapb[g]/max(1,sum(gapb.values()))*100:.0f}%'] for g in ('gap<=5min','gap 5-60min','gap>60min')])
P('### G3. What preceded the turn (first matching cause, in the order listed)'); P()
table(['preceding event','all non-first turns','miss turns','miss rate','share of misses'],[[c,causeN[c],cause[c],f'{cause[c]/max(1,causeN[c])*100:.1f}%',f'{cause[c]/max(1,sum(cause.values()))*100:.0f}%'] for c in ['background-task notification','user message / SendMessage resume','build wait (p wait / lean_check)','after bg-start','none of these']])
P('Cause detection is a text heuristic: "task-notification" in a user message, any other user text turn (SendMessage resumes arrive as such), tool results of `./p wait` or *lean_check*, Bash run_in_background starts. A resume carries no marker other than the gap and the user text.'); P()
# H
P('## H. Trends by day per task'); P()
days=sorted({r['day'] for r in R})
def sp(x): return sum(r['cost_usd'] for r in x)
def nturn(r): return len(TT.get(r['agent_id'],[]))
def hrow(x,kind):
    if not x: return None
    good=[r for r in x if r['outcome']==('landed' if kind=='lean' else 'done')]
    bad=[r for r in x if r['outcome'] in('released','blocked')]
    return [len(x),f'{med([r["cost_usd"] for r in x]):.2f}',f'{sp(x)/len(good):.2f}' if good else '-',f'{med([r["peak_context"] for r in x])/1000:.0f}k',f'{med([nturn(r) for r in x]):.0f}',f'{len(bad)/len(x)*100:.0f}%']
HH=['day','n','median $','$ per '+'good outcome','median peak ctx','median turns','released+blocked']
for tr,kind,lab in (('lean','lean','landing'),('thinking','thinking','done part')):
    P(f'### H1. {tr} track ($ per {lab} = all that day\'s {tr} spend / its {lab}s)'); P()
    X=[r for r in R if r['track']==tr]
    table([HH[0],HH[1],HH[2],f'$ per {lab}']+HH[4:],[[d]+hrow([r for r in X if r['day']==d],kind) for d in days if any(r['day']==d for r in X)])
P('### H2. By class where present (n / median $ / median turns / released+blocked share), per day'); P()
for cl in ('grind','jump','review','audit','lit','synthesis'):
    X=[r for r in R if r['cls']==cl]
    if not X: continue
    P(f'{cl}: '+'; '.join(f"{d[5:]}: n={len(y)} ${med([r['cost_usd'] for r in y]):.2f} t={med([nturn(r) for r in y]):.0f} rb={sum(1 for r in y if r['outcome'] in ('released','blocked'))/len(y)*100:.0f}%" for d in days for y in [[r for r in X if r['day']==d]] if y)); P()
P('### H3. Model mix per day (runs, and share of day $)'); P()
table(['day','Opus n','Fable n','Sonnet n','Opus $','Fable $','Sonnet $','median $ all','median turns all'],[[d]+[sum(1 for r in R if r['day']==d and r['model']==m) for m in ('Opus','Fable','Sonnet')]+[f"{sum(r['cost_usd'] for r in R if r['day']==d and r['model']==m):.0f}" for m in ('Opus','Fable','Sonnet')]+[f"{med([r['cost_usd'] for r in R if r['day']==d]):.2f}",f"{med([nturn(r) for r in R if r['day']==d]):.0f}"] for d in days])
P('Track mix per day (n lean / thinking / other): '+'; '.join(f"{d[5:]}: {sum(1 for r in R if r['day']==d and r['track']=='lean')}/{sum(1 for r in R if r['day']==d and r['track']=='thinking')}/{sum(1 for r in R if r['day']==d and r['track'] not in ('lean','thinking'))}" for d in days)+'. Brief wording is not in the log; the only brief signal available is the `class` field (first present 12 Dec) and "budget $N" text in spawn prompts (not re-tabulated here).'); P()
P('### Held out of sample'); P()
import os
top='<home>/.claude/projects/-Users-mali-projects-principia-collatz/'
P(f'Both scan scripts read only files named agent-*.jsonl under .../f3e2e5b2-.../subagents/. The coordinator session transcript is the separate top-level file {top.split("/")[-2]}/f3e2e5b2-345e-44a0-b5b5-d392eb9f1a11.jsonl (exists: {os.path.exists(top+"f3e2e5b2-345e-44a0-b5b5-d392eb9f1a11.jsonl")}); it was never opened. Check: agent_ids in log/workers.jsonl equal to the session id: {sum(1 for r in rows if r["agent_id"]=="f3e2e5b2-345e-44a0-b5b5-d392eb9f1a11")}. Correction to section D: earlier turn counts doubled streamed chunks; the start-up-context estimate in D now uses deduped turn counts.')
open('DATA.md','a').write('\n'.join(L)+'\n')
