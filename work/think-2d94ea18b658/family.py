# Refined joint F6 family with 3-adic control at the non-small center C0 = 34083991.  Bonehead5, exact integers.
# python3 -I family.py <q list...>
import sys
sys.path.insert(0,'<repo>/work/think-2d94ea18b658')
from t4 import *
sys.set_int_max_str_digits(0)
C0=34083991
def v3(n):
    v=0
    while n%3==0: n//=3; v+=1
    return v
# (0) family constants
for v in range(5):
    t=60341999+3**17*v; B=(8192*t-34)//3
    assert (8192*t-34)%3==0 and B%3**16==C0 and (9*B-1)%3**18==306755918
    assert (t-112019)%3**11==0 and ((t-112019)//3**11-340)%729==0
# (1) C0 has no ancestor x with K*x<=C0 : orbits of x<=C0//K never reach C0 (they reach 1 below C0)
mx=0
for x in range(1,C0//K+1):
    y=x
    while y!=1:
        assert y!=C0; mx=max(mx,y); y=T(y)
print('C0//K =',C0//K,'max orbit value of x<=C0//K:',mx,'< C0:',mx<C0)
# (2) phases d0(q) = least d>=0 with 3^q | 2^d*C0+1 (2 is a primitive root mod 3^q)
def d0list(Q):
    out=[None]; d=None
    for q in range(1,Q+1):
        m=3**q
        if q==1: d=[x for x in range(2) if (pow(2,x,m)*C0+1)%m==0][0]
        else:
            per=2*3**(q-2)
            for i in range(3):
                if (pow(2,d+i*per,m)*C0+1)%m==0: d=d+i*per; break
            else: raise Exception
        out.append(d)
    return out
QMAX=max(int(a) for a in sys.argv[1:])
d0=d0list(QMAX)
print('d0(q), q=1..24:',d0[1:25])
print('jump levels q<=60 (d0(q)>d0(q-1)):',[q for q in range(2,min(61,QMAX+1)) if d0[q]>d0[q-1]])
def member(q,hmin=1):
    assert q>=16 and d0[q]>d0[q-1]
    M=3**(q+1)
    tau=(3*C0+34)*pow(8192,-1,M)%M
    h=hmin
    while True:
        w=tau*pow(pow(2,h,M),-1,M)%M
        if w%2==0: w+=M
        # S certificate condition (S): 3^(h+8) >= 2^(h+8+bitlen(w))   (live rows are checked exactly below anyway)
        if 3**(h+8) >= 2**(h+8+w.bit_length()): break
        h+=1
    return h,w
for q in [int(a) for a in sys.argv[1:]]:
    if not d0[q]>d0[q-1]:
        print('q',q,'is not a jump level; skip'); continue
    h,w=member(q); t=2**h*w; B=(8192*t-34)//3; C=(2**25*t-331858)//3**9
    v=(t-60341999)//3**17
    assert (t-60341999)%3**17==0 and v>0 and w%2==1 and B%3**q==C0 and B%144==10 and C%144==10 and 0<C<B
    X=15447551743+33059881728*v; Y=10159755591+21743271936*v
    def it(x,n):
        for _ in range(n): x=T(x)
        return x
    assert it(Y,20)==X and it(X,8)==3**8*t-1 and it(B,4)==512*t-2 and it(C,16)==512*t-2
    assert it(9*B-1,h+13)==3**(h+5)*w-1 and it(B,h+13)==3**(h+8)*w-1
    x=it(9*C-1,23); assert x==108*t-1
    assert it(x,h+2)==3**(h+5)*w-1          # 9C-1 reaches the low tower at clock h+25
    rB=[r[0] for r in live_rows(B) if r[1] is None]; rC=[r[0] for r in live_rows(C) if r[1] is None]
    L=log2(B); ck=clock(B)
    Fl=forward(B,B); Fu=forward(B,9*B-1)
    # bank(B,B) exactly: any d<R, h'<R with 3^h' | 2^d B+1 and K*(2^h' u-1)<=B
    R=log2(B+1)+1; bl=False; maxv=0
    for d in range(R):
        N=(B<<d)+1; vv=v3(N); maxv=max(maxv,vv)
        for hh in range(min(vv,R-1)+1):
            u=N//3**hh; y=(u<<hh)-1
            if u>0 and y>0 and K*y<=B: bl=True
    print('q',q,'h',h,'w bits',w.bit_length(),'log2B',L,'clock',ck,'clock<=q',ck<=q,'d0(q)>log2(B+1):',d0[q]>R,
          '| live rows B',rB,'C',rC,'| Fl',Fl,'Fu',Fu,'bank(B,B)',bl,'max v3(2^d B+1), d<R:',maxv,flush=True)
