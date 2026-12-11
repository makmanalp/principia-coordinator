import sys,random,collections
sys.path.insert(0,'<repo>/work/think-bd366b6c45d1')
from nat import rays,T
random.seed(11)
K=196609
assert all(pb<K*sb and ps<=K*ss for sb,ss,pb,ps in rays)
below=[i for i,(sb,ss,pb,ps) in enumerate(rays) if ps<ss and pb<sb]
print('rays with parent<source for all t:',len(below),'of',len(rays))
print('source residues mod 3:',collections.Counter(sb%3 for sb,ss,_,_ in rays),' mod 4:',collections.Counter(sb%4 for sb,ss,_,_ in rays),'stride gcds with 12:',collections.Counter(ss%12 for sb,ss,_,_ in rays))
idx=collections.defaultdict(list)
for i,(sb,ss,pb,ps) in enumerate(rays): idx[ss].append((sb%ss,sb,i))
tab={ss:collections.defaultdict(list) for ss in idx}
for ss,L in idx.items():
    for r,sb,i in L: tab[ss][r].append((sb,i))
N=400000; hit=0; nreq=collections.Counter(); allbelow=0; somebelow=0
for _ in range(N):
    n=random.getrandbits(90)|(1<<89)
    rs=[i for ss in tab for (sb,i) in tab[ss].get(n%ss,())]
    if rs:
        hit+=1; nreq[len(rs)]+=1
        b=[rays[i][3]<rays[i][1] for i in rs]
        allbelow+=all(b); somebelow+=any(b)
print('density of sources (MC, N=%d): %.5f'%(N,hit/N),'requests per source',sorted(nreq.items()),'all parents<n: %.4f some: %.4f (of sources)'%(allbelow/hit,somebelow/hit))
# classical comparison: fraction of n not == 2 mod 3 with stopping time > 11 parity steps... report odd, 3 mod 4 share
