exec(open('hank.py').read().split('for p in (2,3,7)')[0])
def single(X,L,T,p,name,N=None):
    N=N or X//32; c=comps(L,T); roots=sorted(set(c[1:])); viol=[]; dep=0
    for r0 in roots:
        f=[0]+[1 if c[n]==r0 else 0 for n in range(1,L+1)]
        const=len(set(f[1:2*X+1]))==1
        H=[[f[n+j] if n+j<=L else 0 for j in range(N)] for n in range(X,2*X)]
        r=rank(H,p); dep+=r<N
        if (r<N)!=const: viol.append((r0,r,sum(f[X:2*X+N-1])))
    print(name,'X',X,'L',L,'p',p,'N',N,'single-component labels',len(roots),'dependent',dep,'violations',len(viol),viol[:3])
single(512,1536,T3,2,'3x+1'); single(512,1536,T3,3,'3x+1'); single(768,2304,T3,2,'3x+1'); single(1024,3072,T3,2,'3x+1')
single(512,1536,T5,2,'5x+1 control'); single(512,1536,T3,2,'3x+1 mutated N=X/2',N=256)
