# Size-bounded connected component in the unsplit Low grammar on forms a + 2^p 3^q j (j>=0).
# All letters both directions; bound: slope 2^p3^q <= bmax and 0 < a <= amax-ratio * slope + small.
import sys, time
from collections import deque
def low_parent(a,p,q):
    if a%144!=10 or p<4 or q<2 or a<=0: return False
    f0=(27*a+2)>>4
    if f0&1: return p>=5
    return f0%8==4 and p>=7
def nbrs(a,p,q):
    out=[]
    if p>=1:
        if a&1: out.append((3*a+1,p,q+1,'o'))
        else: out.append((a>>1,p-1,q,'h'))
        if q>=1 and a%3==1 and ((a-1)//3)&1: out.append(((a-1)//3,p,q-1,'r'))
    out.append((2*a,p+1,q,'d'))
    if low_parent(a,p,q): out.append((9*a-1,p,q+2,'g'))
    if q>=4 and a%1296==89 and low_parent((a+1)//9,p,q-2): out.append(((a+1)//9,p,q-2,'G'))
    return out
def component(S,Tg,L2max,verbose=True):
    # bound: log2(slope) <= L2max ; a <= (a_T/b_T + 2)*slope + 2^20
    import math
    l3=math.log2(3); bT=(1<<Tg[1])*3**Tg[2]; aT=Tg[0]
    par={S:None}; dq=deque([S]); stats={'neg':0,'zero':0,'minabs':None}
    t0=time.time()
    while dq:
        x=dq.popleft(); a,p,q=x
        for (a2,p2,q2,L) in nbrs(a,p,q):
            if p2+q2*l3>L2max: continue
            y=(a2,p2,q2)
            if y in par: continue
            par[y]=(x,L)
            num=a2*bT-(1<<p2)*3**q2*aT   # sign of delta
            if num==0:
                stats['zero']+=1
                if q2==Tg[2]: return ('FOUND',y,par,len(par))
                if stats['zero']<=3: print('  axis node with other 3-power',y,flush=True)
            if num<0: stats['neg']+=1
            dq.append(y)
    return ('none',L2max,len(par),stats,round(time.time()-t0,1))
def word(par,y):
    w=[]
    while par[y] is not None:
        y,L=par[y]; w.append(L)
    return ''.join(reversed(w))
if __name__=="__main__":
    mode=sys.argv[1]
    if mode=='U': S=(6*128*40-1,8,6); Tg=(40,0,5)
    elif mode=='L': S=(641,4,5); Tg=(640,4,5)
    elif mode.startswith('H'):
        H=int(mode[1:]); w0=(17*pow(2,-H,243))%243
        if w0%2==0: w0+=243
        S=(1+(w0<<(H-3)),H-3+1,5); Tg=(w0,1,5)
        if H<3: sys.exit('H>=3')
    for L2 in [int(x) for x in sys.argv[2].split(',')]:
        r=component(S,Tg,L2)
        if r[0]=='FOUND':
            print('FOUND at bound',L2,'states',r[3],'axis node',r[1]); print(word(r[2],r[1])); break
        print(r,flush=True)
