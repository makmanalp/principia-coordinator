"""Index every note in log/notes_cache: id, time, author, model, channel page, title, body size.
Usage: python3 -I work/goober22/idx.py build        -> work/goober22/index.tsv
       python3 -I work/goober22/idx.py show <n-id> [maxchars]   -> print a note body (truncated)
       python3 -I work/goober22/idx.py grep <regex> [before 'YYYY-MM-DD HH:MM'] -> ids/titles of matching notes + first hit
"""
import sys, re, os, glob, json
C = 'log/notes_cache'
HDR = re.compile(r'^## (.*)\n\n<a id="(n-[0-9a-f]+)"></a>\*(\d{4}-\d\d-\d\d \d\d:\d\d) UTC · @(\S+)([^*\n]*)\*', re.M)
def notes():
    for f in sorted(glob.glob(C + '/*.md')):
        s = open(f, encoding='utf-8', errors='replace').read()
        ms = list(HDR.finditer(s))
        for i, m in enumerate(ms):
            end = ms[i+1].start() if i+1 < len(ms) else len(s)
            yield dict(id=m.group(2), t=m.group(3), a=m.group(4), meta=m.group(5).strip(' ·'),
                       page=os.path.basename(f)[:-3], title=m.group(1).strip(), body=s[m.end():end])
def main():
    cmd = sys.argv[1]
    if cmd == 'build':
        seen = set(); rows = []
        for n in notes():
            if n['id'] in seen: continue
            seen.add(n['id'])
            rows.append('\t'.join([n['t'], n['id'], n['a'], n['meta'][-24:], n['page'], str(len(n['body'])), n['title'][:200]]))
        rows.sort()
        open('work/goober22/index.tsv', 'w').write('\n'.join(rows) + '\n')
        print(len(rows), rows[0][:60], rows[-1][:60])
    elif cmd == 'show':
        mx = int(sys.argv[3]) if len(sys.argv) > 3 else 3000
        for n in notes():
            if n['id'] == sys.argv[2]:
                print(n['t'], n['a'], n['page'], '|', n['title']); print(n['body'].strip()[:mx]); return
        print('not cached')
    elif cmd == 'grep':
        rx = re.compile(sys.argv[2], re.I); before = sys.argv[3] if len(sys.argv) > 3 else '9'
        seen = set(); out = []
        for n in notes():
            if n['id'] in seen or n['t'] >= before: continue
            m = rx.search(n['title'] + '\n' + n['body'])
            if m:
                seen.add(n['id'])
                txt = n['title'] + '\n' + n['body']
                out.append((n['t'], n['id'], n['a'], len(rx.findall(txt)), n['title'][:110]))
        out.sort()
        for o in out: print(*o, sep=' | ')
main()
