"""Buy graph + bases + least integer ranks from check.out (output of check_rel2.py on every cover)."""
import re,itertools,sys
from fractions import Fraction as F
from math import ceil,floor
covers=[];cur=None
for l in open('check.out'):
    if l.startswith('## '): cur={'file':l.split()[1].split('/')[-1],'buy':{}}; covers.append(cur)
    elif l.startswith('OK target'):
        m=re.match(r"OK target (\d+) .*?: (\d+) progressions.*lcm of moduli (\d+), (\d+) letters, (\d+) gates",l)
        cur['T']=m.group(1);cur['prog']=int(m.group(2));cur['lcm']=int(m.group(3));cur['letters']=int(m.group(4));cur['gates']=int(m.group(5))
    else:
        m=re.match(r"\s+(\w+) \[(\d+), (\d+), (\d+)\] max (\d+)(?:/(\d+))? min",l)
        if m:
            r=F(int(m.group(5)),int(m.group(6) or 1))
            if m.group(1)=='own': assert r<=1; cur['own']=r  # r==1 only as a sup: checker enforces c<B0 and cs<=Bs, so c<B for every t
            else: cur['buy'][m.group(1)]=(r,int(m.group(2)))
def f2(n):
    a=b=0
    while n%2==0:n//=2;a+=1
    while n%3==0:n//=3;b+=1
    assert n==1; return '2^%d 3^%d'%(a,b)
print('COVERS')
for i,c in enumerate(covers):
    print(i,c['T'],'<-',' '.join('%s:%.2f(%d)'%(y,float(r),n) for y,(r,n) in sorted(c['buy'].items())),'| own %.4f | %d prog, lcm %s, %d letters, %d gates | %s'%(float(c.get('own',0)),c['prog'],f2(c['lcm']),c['letters'],c['gates'],c['file']))
ROWS=['213','214','224','235','303','313','314','325']
def rank(sel,base):
    """sel: dict target->cover; least integer multipliers with lam_Y*rho < lam_T strictly (lam_T=floor(max)+1); None if cyclic."""
    lam={b:1 for b in base}; todo=dict(sel)
    while todo:
        prog=False
        for T,c in list(todo.items()):
            if all(y in lam for y in c['buy']):
                mx=max(lam[y]*r for y,(r,_) in c['buy'].items()); lam[T]=floor(mx)+1
                assert all(lam[y]*r<lam[T] for y,(r,_) in c['buy'].items()); del todo[T]; prog=True
        if not prog: return None
    return lam
byT={}
for c in covers: byT.setdefault(c['T'],[]).append(c)
res={}
for k in range(0,9):
    for base in itertools.combinations(ROWS,k):
        rest=[r for r in ROWS if r not in base]
        if any(r not in byT for r in rest): continue
        best=None
        for pick in itertools.product(*[byT[r] for r in rest]):
            sel={c['T']:c for c in pick}
            if any(set(c['buy'])-set(ROWS) for c in pick): continue
            lam=rank(sel,base)
            if lam and (best is None or max(lam.values())<max(best[0].values())): best=(lam,sel)
        if best: res[base]=best
mn=min(len(b) for b in res)
print('\nACYCLIC BASES: sizes',sorted({len(b) for b in res}),'; minimal size',mn)
minimal=[b for b in res if not any(set(o)<set(b) for o in res)]
for b in minimal:
    lam,sel=res[b]
    print('\nBASE',b,' C =',max(lam.values()),' charged 152C =',152*max(lam.values()))
    for T in sorted(sel,key=lambda t:lam[t]): 
        c=sel[T]; bind=max(c['buy'],key=lambda y:lam[y]*c['buy'][y][0])
        print('  lam_%s = %d  via %s  binding %s (%s)'%(T,lam[T],c['file'],bind,c['buy'][bind][0]))

# ---- named scenarios (every inequality lam_Y*rho < lam_T re-asserted inside rank()) ----
def show(name,base,idx,alt=()):
    sel={covers[i]['T']:covers[i] for i in idx}; lam=rank(sel,base); assert lam,name
    for i in alt:   # alternative covers that must also hold at the same multipliers
        c=covers[i]; assert all(lam[y]*r<lam[c['T']] for y,(r,_) in c['buy'].items()),(name,i)
    C=max(lam.values()); print('\n'+name,'base',base,'covers',idx,'also valid for covers',list(alt))
    print('  '+', '.join('lam_%s=%d'%(t,lam[t]) for t in sorted(lam,key=lambda t:(lam[t],t)) if lam[t]>1),'; C=%d ; 152C=%d'%(C,152*C))
    n=sum(len(covers[i]['buy']) for i in list(idx)+list(alt)); print('  inequalities checked:',n)
show('A (314-free spine)',('224','235','303'),[13,9,1,4,11],alt=[3])
show('A-charged314 (314 removed, charged)',('224','235','303'),[13,9,1,4])
show('B',('224','303','314'),[14,6,7,0,3],alt=[8])
show('Bmin',('224','303','314'),[14,6,7,1,5])
show('Six',('235','303','313','314'),[2,5])
# which covers survive charging a row (no gate in it)
for ch in (['235'],['314'],['235','314'],['224','325']):
    print('charged',ch,'-> covers with no such gate:',[i for i,c in enumerate(covers) if c['T'] not in ch and not set(c['buy'])&set(ch)])
# cycles among 235,314,325 blocking base {224,303}
print('rho(235<-314)*rho(314<-235) =',float(covers[6]['buy']['314'][0]*covers[11]['buy']['235'][0]))
print('\n==== TWO-ROW')
show('Two',('224','303'),[15,14,6,7,0,3],alt=[8,1,4])
c=covers
lam={'224':1,'303':1}
def need(i): return max(lam[y]*r for y,(r,_) in c[i]['buy'].items())
for T,i in (('314',15),('325',14),('235',6),('313',7),('213',0)):
    lam[T]=floor(need(i))+1
lam['214']=24583*lam['213']
n=0
for i in (15,14,6,7,8,0,3):
    for y,(r,_) in c[i]['buy'].items(): assert lam[y]*r<lam[c[i]['T']],(i,y); n+=1
for y in lam: 
    if y!='214': assert 24583*lam[y]<=lam['214']; n+=1
print('landed-compatible rank',lam,'ineq',n,'C',lam['214'],'152C',152*lam['214'])
