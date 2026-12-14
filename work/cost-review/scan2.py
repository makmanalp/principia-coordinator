#!/usr/bin/env python3 -I
"""Per-turn cache analysis. Writes turns.json: per agent list of [gap_s, ctx, cc, cr, cause_flags]. Stdlib only.
Only reads subagents/*.jsonl (never the coordinator's top-level session file)."""
import json, os, re, collections
from datetime import datetime
D='<home>/.claude/projects/-Users-mali-projects-principia-collatz/f3e2e5b2-345e-44a0-b5b5-d392eb9f1a11/subagents/'
def ts(s): return datetime.fromisoformat(s.replace('Z','+00:00')).timestamp()
out={}; dupl=0; lines=0
for f in sorted(os.listdir(D)):
    if not f.endswith('.jsonl'): continue
    aid=f[6:-6]; uses={}; turns={}; order=[]
    pending=set()   # flags accumulated since last assistant turn
    prev_ts=None
    for line in open(D+f,errors='replace'):
        try: e=json.loads(line)
        except Exception: continue
        m=e.get('message')
        if not isinstance(m,dict): continue
        c=m.get('content'); t=e.get('type'); 
        try: t_=ts(e['timestamp'])
        except Exception: t_=None
        if t=='assistant':
            u=m.get('usage') or {}
            mid=m.get('id') or e.get('uuid')
            ctx=(u.get('input_tokens',0) or 0)+(u.get('cache_read_input_tokens',0) or 0)+(u.get('cache_creation_input_tokens',0) or 0)
            lines+=1
            if isinstance(c,list):
                for b in c:
                    if b.get('type')=='tool_use': uses[b['id']]=(b['name'],b.get('input') or {})
            if not ctx: continue
            if mid in turns:   # streamed chunk of the same message: keep the later usage, keep first timestamp
                dupl+=1; turns[mid][1:4]=[ctx,u.get('cache_creation_input_tokens',0) or 0,u.get('cache_read_input_tokens',0) or 0]; continue
            gap=(t_-prev_ts) if (t_ and prev_ts) else None
            turns[mid]=[gap,ctx,u.get('cache_creation_input_tokens',0) or 0,u.get('cache_read_input_tokens',0) or 0,sorted(pending)]
            order.append(mid); pending=set(); prev_ts=t_
        elif t=='user':
            if isinstance(c,str):
                pending.add('notif' if 'task-notification' in c or 'background' in c[:300].lower() else 'usermsg')
            elif isinstance(c,list):
                for b in c:
                    if b.get('type')=='text':
                        tx=b.get('text','')
                        pending.add('notif' if 'task-notification' in tx else 'usermsg')
                    if b.get('type')=='tool_result':
                        name,inp=uses.get(b.get('tool_use_id'),('?',{}))
                        cmd=inp.get('command') or ''
                        if name=='Bash' and re.search(r'wait --check|\./p wait|principia wait',cmd): pending.add('wait')
                        elif 'lean_check' in name: pending.add('lean_check')
                        elif name=='Bash' and inp.get('run_in_background'): pending.add('bg_start')
                        elif name in('Task','Agent','SendMessage'): pending.add('agent_msg')
    out[aid]=[turns[m] for m in order]
json.dump(out,open('turns.json','w'))
print(len(out),sum(len(v) for v in out.values()),'dup chunks',dupl,'assistant lines',lines)
