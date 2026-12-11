import sys; sys.path.insert(0,'<repo>/work/dingus17')
from lib import *
from collections import defaultdict
II=[]
for f in ['Row314ThreeClassBooks','Row314OwnRowBooks','Row314MoreOwnRowBooks','Row314NearEightyTwo']: II+=menu_leaves(f)
I4=low_leaves('Row224HeightFourCover',1108,1152); I5=low_leaves('Row224HeightFiveCover',1684,2304); I7=low_leaves('Row224HeightSevenCover',532,9216)
N=h3_nodes()
for i,n in enumerate(N):
    n['idx']=i; n['gates']=[e[:4] for e in n['edges']]
def index(leaves):
    d=defaultdict(dict)
    for l in leaves: d[l['slope']].setdefault(l['const']%l['slope'],[]).append(l)
    return d
IDX={'314':index(II),'h3':index(N),'h4':index(I4),'h5':index(I5),'h7':index(I7)}
def kind(b):
    r=b%288
    if r==82: return '314'
    if r==244:
        if b%576==244: return 'h3'
        if b%1152==1108: return 'h4'
        if b%2304==1684: return 'h5'
        if b%4608==2836: return 'h6'
        if b%9216==532: return 'h7'
        return 'h8+'
    return 'other'
def leaves_of(b):
    k=kind(b); out=[]
    if k not in IDX: return k,out
    for s,d in IDX[k].items():
        for l in d.get(b%s,[]):
            if b>=l['const']: out.append((l,(b-l['const'])//s))
    return k,out
def helpers(l,u): return [g[0]+g[1]*u for g in l['gates']]
def cls314(b):
    if b%576==82: return 'E'
    if b%2304==2098: return 'I2'
    if b%4608==946: return 'I3'
    if b%2304==1522: return 'J2'
    if b%4608==370: return 'J3'
    if b%9216==2674: return 'J4'
    return 'guard'
def h6_leaves():
    t=rd('Row224HeightSixOwnRow'); out=[]
    for m in re.finditer(r'Leaf := ⟨(\d+),(\d+),(\d+),\[(.*?)\]⟩\s*$',t,re.M):
        seed,per,cl=map(int,m.groups()[:3])
        out.append(dict(book='h6OwnRow',const=2836+4608*seed,slope=4608*per,clocks=cl,gates=gates(m.group(4))))
    return out
I6=h6_leaves(); IDX['h6']=index(I6)
