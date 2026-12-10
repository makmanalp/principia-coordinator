# exact description of merge chains for a class w mod 2^K; lines x_j = 3^{-j} w - 1
import sys
def sigs(w,K,js):
    M=1<<K; inv3=pow(3,-1,M); out={}
    for j in js:
        f=w*pow(inv3,j,M)%M if j>=0 else w*pow(3,-j,M)%M
        x=(f-1)%M; o=0;c=0; hist=[]
        for a in range(K):
            if x&1: x=(3*x+1)>>1; c=3*c+(1<<a); o+=1
            else: x>>=1
            hist.append((o-j,c-3**o))
        out[j]=hist
    return out
def first_merge(h1,h2):
    for a,(s,t) in enumerate(zip(h1,h2)):
        if s==t: return a+1
    return None
def comp(w,K,js):
    S=sigs(w,K,js); par={j:j for j in js}
    def f(x):
        while par[x]!=x: x=par[x]
        return x
    edges=[]
    for i in js:
        for k in js:
            if i<k:
                a=first_merge(S[i],S[k])
                if a: edges.append((a,i,k)); par[f(i)]=f(k)
    return sorted(j for j in js if f(j)==f(0)), sorted(edges)
if __name__=='__main__':
    K=int(sys.argv[1]); js=list(range(-12,25))
    M=1<<K; inv3=pow(3,-1,M)
    # C-free search is slow; restrict by necessary condition found by C run? brute force small K only
    for w in range(1,M,2):
        c,e=comp(w,K,js) if K<=14 else (None,None)
        if c and max(c)>=int(sys.argv[2]): print(w,c,[x for x in e if x[1] in c])
