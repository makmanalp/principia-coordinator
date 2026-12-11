import re,collections,json
FD=json.load(open('footdrop.json'))
rows=['| node | subclasses searched | covered (of the mass needing hop 1) | sparser one-hop helper found (share: slope ratio $X/B$) | none found | cheap-class hits |','|---|---|---|---|---|---|']
for nd in ['87','97','1951','1988','2007']:
    need=sum(r[4] for r in FD[nd] if r[2]!='drop1')
    tot=0; rel=collections.Counter(); n=0; ch=0
    for l in open('out_%s.txt'%nd).read().split('\n'):
        if 'CHEAPCLS' in l: ch+=1
        m=re.match(r'F=(\d+)\+2\^(\d+)\*3\^(\d+) z share ([\d.]+) old (\[.*?\]) \| hits (\d+) cheapcls (\d+) \| best own-one: (.*?)  \[',l)
        if not m: continue
        n+=1; sh=float(m.group(4)); tot+=sh; b=m.group(8)
        lr=float(re.search(r'lr (-?[\d.]+)',b).group(1)) if b!='None' else None
        if lr is None or lr<1: rel['none']+=sh
        else: rel[lr]+=sh
    sp=', '.join('%.1f%%: $2^{%.1f}$'%(100*v,k) for k,v in sorted(((k,v) for k,v in rel.items() if k!='none'),key=lambda kv:-kv[1]) if v>=0.001)
    rows.append('| %s | %d | %.1f%% of %.1f%% | %s | %.1f%% | %d |'%(nd,n,100*tot,100*need,sp or '–',100*rel['none'],ch))
s=open('note.md').read().replace('ONEHOP_TABLE','\n'.join(rows))
open('final.md','w').write(s); print('\n'.join(rows)); print(len(s))
