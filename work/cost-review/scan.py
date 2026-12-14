#!/usr/bin/env python3 -I
"""Stream each worker transcript; write per-agent aggregates to agg.json. Stdlib only."""
import json, os, sys, re, collections
D='<home>/.claude/projects/-Users-mali-projects-principia-collatz/f3e2e5b2-345e-44a0-b5b5-d392eb9f1a11/subagents/'
def rsize(c):
    if isinstance(c,str): return len(c)
    if isinstance(c,list):
        return sum(len(b.get('text','')) if b.get('type')=='text' else 0 for b in c if isinstance(b,dict))
    return len(json.dumps(c))
def label(name,inp):
    if name=='Bash':
        cmd=(inp.get('command') or '')
        if re.search(r'\./p lit|principia lit|\bp lit\b',cmd): return 'Bash:p lit'
        if re.search(r'\./p wait|principia wait|\bwait --check',cmd): return 'Bash:p wait'
        if re.search(r'lean_cache|\./p lean|principia lean',cmd): return 'Bash:p lean'
        if re.search(r'\./p (note|notes|chat|feed|parts|tracker|changes|queue|steer)',cmd): return 'Bash:p read-cmds'
        if re.search(r'\./p ',cmd): return 'Bash:p other'
        if re.search(r'curl',cmd): return 'Bash:curl'
        if re.search(r'python3?',cmd): return 'Bash:python'
        return 'Bash:other'
    if name=='Read': return 'Read:lean' if (inp.get('file_path') or '').endswith('.lean') else 'Read:other'
    return name
def nimg(c):
    return sum(1 for b in c if isinstance(b,dict) and b.get('type')=='image') if isinstance(c,list) else 0
def spill(c):
    t=c if isinstance(c,str) else ' '.join(b.get('text','') for b in c if isinstance(b,dict) and b.get('type')=='text') if isinstance(c,list) else ''
    m=re.match(r'\s*Error: result \(([\d,]+) characters',t)
    return int(m.group(1).replace(',','')) if m else None
out={}
for f in sorted(os.listdir(D)):
    if not f.endswith('.jsonl'): continue
    aid=f[6:-6]
    uses={}; bytool=collections.Counter(); cnt=collections.Counter(); top=[]
    budget=None; reads=collections.Counter(); first_ctx=None; maxctx=0; nturn=0
    ns_sizes=[]; ns_inline=[]; spills=collections.Counter(); spill_n=collections.Counter(); images=0; waits=0; wait_chars=0
    for line in open(D+f,errors='replace'):
        try: e=json.loads(line)
        except Exception: continue
        m=e.get('message')
        if not isinstance(m,dict): continue
        c=m.get('content')
        if budget is None and e.get('type')=='user' and isinstance(c,str):
            bm=re.findall(r'(?:budget|hard stop|about|cap)[^.\n]{0,40}?\$\s?(\d+(?:\.\d+)?)',c,re.I); budget=[float(x) for x in bm][:3]
        if e.get('type')=='assistant':
            u=m.get('usage') or {}
            ctx=(u.get('input_tokens',0) or 0)+(u.get('cache_read_input_tokens',0) or 0)+(u.get('cache_creation_input_tokens',0) or 0)
            if ctx:
                nturn+=1
                if first_ctx is None: first_ctx=ctx
                maxctx=max(maxctx,ctx)
            if isinstance(c,list):
                for b in c:
                    if b.get('type')=='tool_use':
                        inp=b.get('input') or {}
                        uses[b['id']]=(b['name'],inp)
                        if b['name']=='Read' and inp.get('file_path'): reads[inp['file_path']]+=1
                        if b['name']=='Bash':
                            mm=re.search(r'(?:cat|sed -n \S+|head(?: -\w+)?|tail(?: -\w+)?)\s+(/\S+\.\w+)',inp.get('command') or '')
        elif e.get('type')=='user' and isinstance(c,list):
            for b in c:
                if b.get('type')=='tool_result':
                    name,inp=uses.get(b.get('tool_use_id'),('?',{}))
                    n=rsize(b.get('content'))
                    lab=label(name,inp)
                    bytool[lab]+=n; cnt[lab]+=1
                    images+=nimg(b.get('content'))
                    sp_=spill(b.get('content'))
                    if sp_: spills[lab]+=sp_; spill_n[lab]+=1
                    if name.startswith('mcp__principia__collatz_next_step'): ns_sizes.append(sp_ or n); ns_inline.append(n)
                    top.append((n,name,json.dumps(inp)[:80]))
    top.sort(reverse=True)
    out[aid]=dict(bytool=bytool,cnt=cnt,top=top[:15],rereads={p:k for p,k in reads.items() if k>1},
                  reads_total=sum(reads.values()),first_ctx=first_ctx,maxctx=maxctx,nturn=nturn,ns_sizes=ns_sizes,budget=budget,spills=spills,spill_n=spill_n,images=images,ns_inline=ns_inline)
json.dump(out,open('agg.json','w'))
print(len(out))
