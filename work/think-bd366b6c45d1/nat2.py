import sys
sys.path.insert(0,"<repo>/work/think-bd366b6c45d1")
from nat import *
K=196609
def log2(n): return n.bit_length()-1
def F(B,x):
    for i in range(log2(B)+2):
        if 0<x and K*x<=B: return True
        x=T(x)
    return False
def bank(B,Z):
    R=log2(B+1)+1
    for d in range(R):
        N=(Z<<d)+1; p=1
        for h in range(R):
            if N%p: break
            u=N//p; y=(u<<h)-1
            if u>0 and y>0 and K*y<=B: return True
            p*=3
    return False
def search(B,fuel,x):
    # exists inverse path of length<=fuel to 0<y, K*y<=B
    lim=B//K
    def rec(x,f):
        if 0<x<=lim: return True
        if f==0: return False
        if x*2**f > lim*3**f: return False
        if x%3==2 and rec((2*x-1)//3,f-1): return True
        return rec(2*x,f-1)
    return rec(x,fuel)
def test4(B):
    f=log2(B)+1
    Fl=F(B,B);Fu=F(B,9*B-1);bl=bank(B,B);bu=bank(B,6*B-1)
    au=search(B,f,9*B-1); al=search(B,f,B)
    return ((Fl or bl) and (Fu or bu)) or (Fl and au) or (al and au), dict(Fl=Fl,Fu=Fu,bl=bl,bu=bu,al=al,au=au)
if __name__=='__main__':
    sols=[(25,336459935,431641847),(25,752461247,965326709),(25,618427631,793376021)]
    q,x,y=sols[int(sys.argv[1])]; j0=(x-2)//27;a0=(y-2)//27
    hits=0
    for s in range(int(sys.argv[2]),int(sys.argv[3])):
        j=j0+2**q*s;a=a0+3**16*s;c=10+144*j;B=10+144*a
        rc=[r for r in live_rows(c) if r[1] is None]
        if not rc: continue
        rb=[r for r in live_rows(B) if r[1] is None]
        if not rb: 
            print('s',s,'c live',[r[0] for r in rc],'B not sparse'); continue
        t,d=test4(B)
        print('s',s,'a',a,'B',B,'c rows',[r[0] for r in rc],'B rows',[r[0] for r in rb],'test4',t,d,flush=True)
