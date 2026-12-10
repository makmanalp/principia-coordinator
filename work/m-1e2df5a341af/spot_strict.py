# independent integer spot check of a relative cover: random k, concrete integers only
import sys,random
CL={'213':(46,144),'224':(244,288),'235':(568,576),'303':(91,144),'313':(118,288),'314':(82,288),'325':(460,576),'214':(10,144),'225':(28,288)}
PR={'314':(3,1,4),'325':(3,2,5),'224':(2,2,4),'235':(2,3,5),'303':(3,0,3),'213':(2,1,3),'214':(2,1,4),'313':(3,1,3)}
L=open(sys.argv[1]).read().split('\n'); h=L[0].split(); tgt=h[2]; allowed=h[4].split(',')
g,d,D=PR[tgt]; r,m=CL[tgt]; rows=[l.split() for l in L[2:] if l.strip()]
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def walk(x,w,B):
    for c in w.strip('-'):
        if c in 'HO':
            assert (x%2==0)==(c=='H'); x=T(x)
        elif c=='D': x=2*x
        elif c=='I':
            assert x%3==2; x=(2*x-1)//3; assert x%2==1
        else:
            if c=='G': p=x; x=9*x-1
            else:
                assert x%9==8; p=(x+1)//9; x=p
            assert p%9==1 and p>0
            ok=any(p%CL[a][1]==CL[a][0] for a in allowed) or (p%m==r and p<B)
            assert ok,(p,B)
    return x
random.seed(1); n=0
for _ in range(20000):
    k=random.randrange(10**random.randrange(1,12))
    hit=[R for R in rows if k%int(R[1])==int(R[0])]; assert len(hit)==1
    B=r+m*k; u=B>>d; v=(3**D*u-1)>>g; assert v%2==1 and u%2==1
    assert walk(u,hit[0][2],B)==walk(v,hit[0][3],B); n+=1
print('spot OK',sys.argv[1],n)
