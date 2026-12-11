import re,glob,collections,json
FD=json.load(open('footdrop.json'))
for nd in ['87','97','1951','1988','2007']:
    need=sum(r[4] for r in FD[nd] if r[2]!='drop1')
    tot=0; rel=collections.Counter(); n=0; ch=0; st=collections.Counter()
    try: L=open('out_%s.txt'%nd).read().split('\n')
    except Exception: continue
    for l in L:
        if 'CHEAPCLS' in l: ch+=1
        m=re.match(r'F=(\d+)\+2\^(\d+)\*3\^(\d+) z share ([\d.]+) old (\[.*?\]) \| hits (\d+) cheapcls (\d+) \| best own-one: (.*?)  \[',l)
        if not m: continue
        n+=1; sh=float(m.group(4)); tot+=sh
        b=m.group(8)
        if b!='None':
            lr=float(re.search(r'lr (-?[\d.]+)',b).group(1)); rel[lr]+=sh; st[(lr,re.search(r'state (\d+)',b).group(1))]+=sh
        else: rel['none']+=sh
    print('| %s | %d | %.1f%% of %.1f%% | %d | %s |'%(nd,n,100*tot,100*need,ch,'; '.join('%s: %.1f%%'%(('ratio 2^%.1f'%k) if k!='none' else 'none',100*v) for k,v in sorted(rel.items(),key=lambda kv:-kv[1]))))
