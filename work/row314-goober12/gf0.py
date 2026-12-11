import sys
sys.path.insert(0,'<repo>/work/think-acddea96310f/d2')
sys.path.insert(0,'<repo>/work/think-046038e8269f')
sys.path.insert(0,'<repo>/work/price-game-dunce4')
from split import classify
from pg import cname
MM=int(sys.argv[1]); done=set(); out=open(sys.argv[2],'w'); n={}
for m in range(6,MM+1):
    P=1<<(m-5)
    for h in range(P):
        B=82+288*h; x,y=B,9*B-1; o1=o2=0
        for _ in range(m):
            if x&1: x=(3*x+1)//2; o1+=1
            else: x//=2
            if y&1: y=(3*y+1)//2; o2+=1
            else: y//=2
        if x==y and o1==o2+2:
            if any((p,h%(1<<p)) in done for p in range(1,m-5)): continue
            c=cname(classify(B,288*P))
            if c in ('o1','o25','o26') and h%32768!=20871:
                done.add((m-5,h)); n[c]=n.get(c,0)+2.0**-(m-5); print("C",m-5,h,0,c,file=out)
print(n)
