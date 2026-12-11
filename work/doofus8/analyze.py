import sys,json,collections,math
sys.path.insert(0,"<repo>/work/doofus8"); from r2lib import *
H=G['H']
A=[json.load(open('kl_%d.json'%s)) for s in (11,12)]
def avg(key):
    d=collections.Counter()
    for a in A:
        for k,v in a[key]: d[tuple(k)]+=v/len(A)
    return d
cw=avg('cellw'); kw=avg('clsw'); tw=avg('termw')
for a in A: print('run: R2 sum-density %.5e  keep %.6f resid %.6f'%(a['Z']*a['acc']['W']/a['N'],a['Z']*a['acc']['keepfrac']/a['N'],a['Z']*a['acc']['resid']/a['N']))
cs=cw.most_common(); cum=0
print('cells with weight:',len(cs))
for n in (1,5,10,25,50,100,200): print(' top',n,'cells: %.3f'%sum(v for k,v in cs[:n]))
print('TOP CELLS  (t=r mod m ; B = 2098+2304 t) node fee share')
for (r,m,idx),v in cs[:14]:
    print('  t=%d mod %d  B=%d mod %d  node %d  claim <%d,%d> fee %d  share %.4f'%(r,m,2098+2304*r,2304*m,idx,H[idx][0],H[idx][1],H[idx][2],v))
print('TOP CALLER (Foot) CLASSES')
ks=kw.most_common()
for n in (10,50,100,300): print(' top',n,'classes: %.3f'%sum(v for k,v in ks[:n]))
for (c,s),v in ks[:10]: print('  B=%d mod %d (=2304*2^%d*3^%d) share %.4f'%(c,s,(lambda x:(x&-x).bit_length()-1)(s//2304), round(math.log((s//2304)/((s//2304)&-(s//2304)),3)) ,v))
print('TOP TERMINAL RAYS (caller cell -> c = a + s v)')
for (r,m,idx,a,s),v in tw.most_common(14): print('  t=%d mod %d node %d : c=%d+%d v  (c/B slope ratio %.3f) share %.4f'%(r,m,idx,a,s,s/(2304*m),v))
