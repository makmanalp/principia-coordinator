# Check the word conditions (c1),(c2),(c3) on every actual accepting pair (y, minimal j), toy cutoff K, exact.
import sys
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def live(n):
    x=n
    for f in range(n.bit_length()+1):
        if 0<x<n: return False
        x=T(x)
    return True
K=int(sys.argv[1]); L=int(sys.argv[2])
best={}
for y in range(1,(1<<(L+1))//K+1):
    x=y
    for j in range(1,L+2):
        x=T(x)
        if x%9==8:
            B=(x+1)//9
            if B%144==10 and B.bit_length()==L+1 and K*y<=B and (4*B-1)%64==39:
                if B not in best or j<best[B][1]: best[B]=(y,j)
ok=bad=0; fl=K.bit_length()-1; m=L+1-fl; pref=set()
for B,(y,j) in best.items():
    if not live(4*B-1): continue
    x=y; a=0; good=True; w=[]
    for i in range(1,j+L+2):
        a+=x&1; w.append(x&1); x=T(x)
        if i==j: aj=a; good&= 1000*3**a>=999*9*K*2**j
        if i<=j: good&= 1001*3**a>1000*2**i
        else: good&= 9000*3**(a-aj)>=3996*2**(i-j)
    good&= y<2**m
    pref.add((j,tuple(w[:m])))
    ok+=good; bad+=(not good)
print('K',K,'L',L,'accepting live B:',ok+bad,'conditions hold:',ok,'fail:',bad,'distinct (j,prefix):',len(pref))
