import sys; sys.path.insert(0,'<repo>/work/dingus17')
from lib import *
from collections import Counter
II=[]
for f in ['Row314ThreeClassBooks','Row314OwnRowBooks','Row314MoreOwnRowBooks','Row314NearEightyTwo']:
    L=menu_leaves(f); II+=L
print('II leaves',len(II),Counter(l['book'] for l in II))
print('II gate-free',sum(1 for l in II if not l['gates']), 'min gates',min(len(l['gates']) for l in II))
I=low_leaves('Row224HeightFourCover',1108,1152)+low_leaves('Row224HeightFiveCover',1684,2304)+low_leaves('Row224HeightSevenCover',532,9216)
print('I leaves',Counter(l['book'] for l in I),'gate-free',sum(1 for l in I if not l['gates']))
N=h3_nodes(); H=h3_headers()
print('h3 nodes',len(N),'headers',len(H), 'match',all((n['seed'],n['period'],n['clocks'],n['fee'])==h for n,h in zip(N,H)))
print('h3 edge-free',sum(1 for n in N if not n['edges']),'prim-only',sum(1 for n in N if all(e[4] is None for e in n['edges'])),'no-prim',sum(1 for n in N if all(e[4] is not None for e in n['edges'])))
def row(c):
    return {244:'224',82:'314'}.get(c%288,'303' if c%144==91 else '?')
print('II gate rows',Counter(row(g[0]) for l in II for g in l['gates']))
print('I gate rows',Counter((l['book'][-9:],row(g[0])) for l in I for g in l['gates']))
print('h3 prim rows',Counter(row(e[0]) for n in N for e in n['edges'] if e[4] is None), 'refs',sum(1 for n in N for e in n['edges'] if e[4] is not None))
print('max fee log2',max(n['fee'] for n in N).bit_length())
