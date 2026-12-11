import sys,json,collections,math
sys.path.insert(0,"<repo>/work/doofus8"); from r2lib import *
KC=json.load(open(S+'d8kc.json'))
cnt=collections.Counter(); kinds=collections.Counter(); cellc=collections.Counter(); notin=0; share=0.0
for a,s in batch:
    h=(a-82)//288
    assert h%8==7,(a,h%8)
    fl,md=classify(h); kinds[(fl,md)]+=1
    hits=[(c,m) for c,m in KC['foot'] if a%m==c and s%m==0]
    part=[(c,m) for c,m in KC['foot'] if a%m==c and s%m!=0]
    for x in hits: cnt[x]+=1
    if not hits: notin+=1
    ci=cell((h-7)//8); cellc[tuple(C[ci][:3])]+=1
    share+=2304.0/s
print('batch callers',len(batch),'kinds',kinds.most_common(),'not inside a Foot class as a whole progression',notin)
print('total share of comp-five callers covered by the 191 progressions: %.3e (log2 %.1f)'%(share,math.log2(share)))
print('distinct Foot classes hit',len(cnt),'top',[(c,m,n) for (c,m),n in cnt.most_common(8)])
print('selector cells hit',len(cellc),cellc.most_common(8))
json.dump(dict(foot=[(c,m,n) for (c,m),n in cnt.items()],cells=[(list(k),n) for k,n in cellc.items()]),open('batchcheck.json','w'))
