"""Per-run cost anatomy of lean worker transcripts. Prints aggregates only.

usage: python3 -I analyze.py [runs|tools|all] [--outcome landed] [--json out.json]
Prices (USD/M tokens, calibrated to log/workers.jsonl): in 3, out 15, cache write 3.75, cache read 0.3.
"""
import json, glob, os, sys, re, statistics
from collections import defaultdict, Counter

ROOT = '<repo>'
P_IN, P_OUT, P_CW, P_CR = 3e-6, 15e-6, 3.75e-6, 0.3e-6
BPT = 3.6  # bytes per token, rough (calibrated below)

def files():
    fs = {}
    for p in glob.glob('<home>/.claude/projects/-Users-mali-projects-principia-collatz/**/agent-*.jsonl', recursive=True):
        fs.setdefault(os.path.basename(p)[6:-6], p)
    return fs

def tsec(s):
    from datetime import datetime
    return datetime.fromisoformat(s.replace('Z', '+00:00')).timestamp()

def rsize(c):
    if isinstance(c, str):
        return len(c)
    if isinstance(c, list):
        return sum(len(b.get('text', '')) if b.get('type') == 'text' else 200 for b in c)
    return 0

def classify(name, inp):
    n = name.replace('mcp__principia__', '')
    if n == 'Bash':
        c = inp.get('command', '')
        if 'begin.py' in c: return 'Bash:begin'
        if 'finish.py' in c: return 'Bash:finish'
        if 'waitland' in c: return 'Bash:waitland'
        if re.search(r'\bsleep\b', c): return 'Bash:sleep'
        if 'curl' in c: return 'Bash:curl'
        if 'pj.py' in c: return 'Bash:pj'
        if 'precheck' in c: return 'Bash:precheck'
        if re.search(r'\b(cat|sed|head|tail|grep|awk|wc)\b', c) and 'python' not in c: return 'Bash:read/grep'
        if 'python' in c: return 'Bash:python'
        if 'mkdir' in c: return 'Bash:mkdir'
        return 'Bash:other'
    if n == 'collatz_do':
        return 'do:' + str(inp.get('action', '?'))
    if n == 'collatz_lean_check':
        return 'lean_check:' + ('land' if inp.get('land') else 'scratch')
    if n == 'Read':
        p = inp.get('file_path', '')
        if p.endswith('CLAUDE.md') or p.endswith('WORKER.md'): return 'Read:docs'
        if p.endswith('.lean'): return 'Read:lean'
        if '/tool-results/' in p or 'spill' in p: return 'Read:spill'
        return 'Read:other'
    return n

def analyze(path):
    msgs = {}  # message id -> (ts, usage, tool_uses)
    order = []
    results = {}  # tool_use_id -> (bytes, ts)
    uses = {}  # tool_use_id -> dict
    for line in open(path):
        try:
            d = json.loads(line)
        except Exception:
            continue
        m = d.get('message') or {}
        if d.get('type') == 'assistant':
            mid = m.get('id')
            if mid not in msgs:
                order.append(mid)
                msgs[mid] = {'ts': tsec(d['timestamp']), 'usage': None, 'tools': [], 'out_text': 0}
            if m.get('usage'):
                msgs[mid]['usage'] = m['usage']
            for b in m.get('content') or []:
                if b.get('type') == 'tool_use':
                    inp = b.get('input') or {}
                    u = {'id': b['id'], 'name': b['name'], 'cls': classify(b['name'], inp),
                         'in_bytes': len(json.dumps(inp)), 'msg': mid, 'inp': inp}
                    if b['id'] not in uses:
                        uses[b['id']] = u
                        msgs[mid]['tools'].append(u)
                elif b.get('type') in ('text', 'thinking'):
                    msgs[mid]['out_text'] += len(b.get('text', '') or b.get('thinking', ''))
        elif d.get('type') == 'user' and isinstance(m.get('content'), list):
            for b in m['content']:
                if b.get('type') == 'tool_result':
                    results[b['tool_use_id']] = (rsize(b.get('content')), tsec(d['timestamp']))
    turns = [msgs[i] for i in order if msgs[i]['usage']]
    ctx = []
    for t in turns:
        u = t['usage']
        t['ctx'] = u.get('input_tokens', 0) + u.get('cache_read_input_tokens', 0) + u.get('cache_creation_input_tokens', 0)
        t['cost'] = (u.get('input_tokens', 0) * P_IN + u.get('output_tokens', 0) * P_OUT +
                     u.get('cache_creation_input_tokens', 0) * P_CW + u.get('cache_read_input_tokens', 0) * P_CR)
    n = len(turns)
    idx = {id(t): i for i, t in enumerate(turns)}
    # attribute carried cost of each tool result: tokens * (cw + cr * remaining turns)
    by_cls = defaultdict(lambda: [0, 0, 0.0, 0])  # calls, bytes, carried $, input bytes
    for i, t in enumerate(turns):
        for u in t['tools']:
            b = results.get(u['id'], (0, 0))[0]
            rem = n - i - 1
            tok = (b + u['in_bytes']) / BPT
            c = tok * (P_CW + P_CR * rem)
            e = by_cls[u['cls']]
            e[0] += 1; e[1] += b; e[2] += c; e[3] += u['in_bytes']
    # cache rewrite events (cache expiry): cw > 30k after first 3 turns
    rewrites = [(i, t['usage'].get('cache_creation_input_tokens', 0)) for i, t in enumerate(turns)
                if i > 2 and t['usage'].get('cache_creation_input_tokens', 0) > 30000]
    rw_cost = sum(c * (P_CW - P_CR) for _, c in rewrites)
    gaps = [turns[i]['ts'] - turns[i - 1]['ts'] for i in range(1, n)]
    # milestones
    def first(pred):
        for i, t in enumerate(turns):
            if any(pred(u) for u in t['tools']):
                return i, t['ctx']
        return None, None
    ms = {
        'next_step': first(lambda u: u['cls'] == 'collatz_next_step'),
        'first_write': first(lambda u: u['name'] in ('Write',) and u['inp'].get('file_path', '').endswith('.lean')),
        'first_check': first(lambda u: u['cls'].startswith('lean_check')),
        'first_land': first(lambda u: u['cls'] == 'lean_check:land'),
    }
    checks = [(i, t['ctx'], u['cls'], u['in_bytes'], results.get(u['id'], (0,))[0])
              for i, t in enumerate(turns) for u in t['tools'] if u['cls'].startswith('lean_check')]
    status = [(i, results.get(u['id'], (0,))[0]) for i, t in enumerate(turns) for u in t['tools'] if u['cls'] == 'do:check_status']
    # repeated reads
    rd = Counter()
    for u in uses.values():
        if u['name'] == 'Read':
            rd[u['inp'].get('file_path', '')] += 1
        elif u['cls'] == 'collatz_read':
            rd['cr:' + str(u['inp'].get('path', u['inp']))] += 1
    rep = sum(v - 1 for v in rd.values() if v > 1)
    big = Counter(u['cls'] for u in uses.values() if results.get(u['id'], (0,))[0] > 10000)
    tot = sum(t['cost'] for t in turns)
    outc = sum(t['usage'].get('output_tokens', 0) * P_OUT for t in turns)
    cwc = sum(t['usage'].get('cache_creation_input_tokens', 0) * P_CW for t in turns)
    crc = sum(t['usage'].get('cache_read_input_tokens', 0) * P_CR for t in turns)
    lean_write_bytes = sum(len(u['inp'].get('content', '')) for u in uses.values() if u['name'] == 'Write')
    edit_bytes = sum(len(u['inp'].get('new_string', '')) + len(u['inp'].get('old_string', '')) for u in uses.values() if u['name'] == 'Edit')
    check_src_bytes = sum(u['in_bytes'] for u in uses.values() if u['cls'].startswith('lean_check'))
    return dict(turns=n, cost=tot, out=outc, cw=cwc, cr=crc, by_cls={k: v for k, v in by_cls.items()},
                rewrites=len(rewrites), rw_cost=rw_cost, gaps_gt300=sum(1 for g in gaps if g > 300),
                gaps_270_330=sum(1 for g in gaps if 240 < g <= 330), ms=ms, checks=checks, status=status,
                rep=rep, rep_files=[(k[-60:], v) for k, v in rd.items() if v > 1], big=big,
                peak=max((t['ctx'] for t in turns), default=0), ctx0=turns[0]['ctx'] if turns else 0,
                write_bytes=lean_write_bytes, edit_bytes=edit_bytes, check_src_bytes=check_src_bytes,
                ctx_series=[t['ctx'] for t in turns],
                series=[(t['ctx'], round(t['cost'],4), t['usage'].get('output_tokens',0), t['usage'].get('cache_creation_input_tokens',0),
                         [u['cls'] for u in t['tools']], sum(results.get(u['id'],(0,))[0] for u in t['tools']), sum(u['in_bytes'] for u in t['tools']),
                         round(t['ts']-turns[i-1]['ts']) if i else 0) for i,t in enumerate(turns)],
                result_bytes=sum(r[0] for r in results.values()))

if __name__ == '__main__':
    fs = files()
    rows = [json.loads(l) for l in open(f'{ROOT}/log/workers.jsonl')]
    sel = [r for r in rows if r.get('track') == 'lean']
    out = {}
    for r in sel:
        a = analyze(fs[r['agent_id']])
        a.pop('ctx_series')
        a['ms'] = {k: list(v) for k, v in a['ms'].items()}
        a['big'] = dict(a['big'])
        out[r['agent_id']] = dict(row=r, a=a)
    json.dump(out, open(f'{ROOT}/work/cost-analysis/runs.json', 'w'))
    print('wrote', len(out))
