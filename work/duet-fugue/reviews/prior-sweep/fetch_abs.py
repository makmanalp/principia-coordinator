import json, sys, time, urllib.request, urllib.parse
rows = [l.rstrip('\n').split('\t') for l in open(sys.argv[1])]
want = set(int(x) for x in sys.argv[2].split(','))
out = open(sys.argv[3], 'w')
for r in rows:
    i = int(r[0])
    if i not in want: continue
    key = r[1]
    abs_ = ''
    try:
        if key.startswith('hexagon:'):
            abs_ = '(hexagon id, no OpenAlex)'
        else:
            url = 'https://api.openalex.org/works/doi:' + urllib.parse.quote(key)
            with urllib.request.urlopen(url, timeout=30) as f:
                d = json.load(f)
            inv = d.get('abstract_inverted_index') or {}
            pos = sorted((p, w) for w, ps in inv.items() for p in ps)
            abs_ = ' '.join(w for _, w in pos)
    except Exception as e:
        abs_ = 'ERR ' + str(e)[:80]
    if not abs_ or abs_.startswith('ERR'):
        z = key.split('zenodo.')[-1] if 'zenodo.' in key else None
        if z:
            try:
                with urllib.request.urlopen('https://zenodo.org/api/records/' + z, timeout=30) as f:
                    d = json.load(f)
                import re
                abs_ = re.sub('<[^>]+>', ' ', d.get('metadata', {}).get('description', ''))
            except Exception as e:
                abs_ = (abs_ or '') + ' | zenodo ERR ' + str(e)[:60]
    out.write('## %d %s | %s\n%s\n\n' % (i, key, r[2][:150], ' '.join(abs_.split())[:1500]))
    out.flush(); time.sleep(0.25)
