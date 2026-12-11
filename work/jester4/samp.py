import sys,random,io,contextlib
sys.path.insert(0,'<repo>/work/footprints')
from lib import *
from fractions import Fraction as Fr
random.seed(1)
def crt(a,m,b,n): return (a+m*((b-a)*pow(m,-1,n)%n))%(m*n)
def LOW(b): return hit(XC,b) or hit(INT,b)
CASES={(-17,-345,-2,-4):[(81470, 11), (33677837, 16), (14913973, 17), (660083347, 20), (1047503836, 20), (3372026770, 20)],
       (-9,-344,7,0):[(92615, 11), (146075, 12), (33895882, 16)],
       (-17,-476,8,2):[(81470, 11), (33677837, 16), (14913973, 17), (660083347, 20), (1047503836, 20), (3372026770, 20)]}
k=int(sys.argv[1])
for (h0,hp,n,s),balls in CASES.items():
    lam=Fr(2)**n*Fr(3)**(-s)
    print('==',h0,hp,(n,s))
    for r,j in balls:
        st={}
        for _ in range(300):
            J=j+6
            h=crt(h0%2**k,2**k,r+3**j*random.randrange(3**6),3**J)+2**k*3**J*random.randrange(1,10**9)
            assert Keep(parent(h)) if h0%2 else Foot(parent(h))
            hc=hp+lam*(h-h0)
            if hc.denominator!=1: st['nonint']=st.get('nonint',0)+1; continue
            hc=int(hc); c=parent(hc); B=parent(h)
            key=('Foot' if Foot(c) else '')+('Low' if LOW(c) else '')+('Keep' if Keep(c) else '')
            # meeting search
            meet=None
            xs=[B]; 
            for _ in range(400): xs.append(T(xs[-1]))
            pos={x:i for i,x in reversed(list(enumerate(xs)))}
            y=c
            for jj in range(600):
                if y in pos: meet=(pos[y],jj); break
                y=T(y)
            xs=[9*B-1]
            for _ in range(400): xs.append(T(xs[-1]))
            pos={x:i for i,x in reversed(list(enumerate(xs)))}
            y=9*c-1; meet2=None
            for jj in range(600):
                if y in pos: meet2=(pos[y],jj); break
                y=T(y)
            key=(key,meet,meet2)
            st[key]=st.get(key,0)+1
        print('  ball',(r,j),sorted(st.items(),key=lambda x:-x[1])[:6])
