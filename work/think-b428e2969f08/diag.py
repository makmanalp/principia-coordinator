import sys
sys.argv=['x','0','0','0','/dev/null']
exec(open('desc.py').read().split("t_start=")[0])
import collections
p=int(sys.stdin.readline()); q=0; P=1<<p
cnt=collections.Counter()
for t0 in range(P):
    a=2098+2304*t0; b=2304*P
    X=orbit(a,b); Y=orbit(9*a-1,9*b)
    for i,(ca,cb) in enumerate(X[1:],1):
        if ca%288==82 and cb%288==0:
            cnt['Xrow']+=1
            if cb<b: cnt['Xrow_desc']+=1; cnt['X_'+str(cls(ca,cb))]+=1
    for j,(ya,yb) in enumerate(Y[1:],1):
        if (ya+1)%9==0 and yb%9==0:
            ca,cb=(ya+1)//9,yb//9
            if ca%288==82 and cb%288==0:
                cnt['Yrow']+=1
                if cb<b: cnt['Yrow_desc']+=1; cnt['Y_'+str(cls(ca,cb))]+=1
print(p,dict(cnt))
