# First-contact census on the -1 tower (shadow model), faster version.  See note for the model.
# state (i,k,nu): form 2^(K+i) 3^k u' + beta, nu = beta mod 3^k.  Start X_e = (0,e+2,-1).
import sys
def lt(i,k,c,d):   # c*2^i*3^k < 2^d  (i may be negative)
    return c*3**k < 2**(d-i) if d-i>=0 else False
def contact(i,k,nu,d):
    if lt(i,k,38,d): return 'interval'
    if k>=2 and nu%9==1 and lt(i,k,1,d): return 'lower'
    if k>=4 and nu%81==8 and 3**k < 9*2**(d-i) if d-i>=0 else False: return 'upper'
    return None
def census(d,e,amax,verbose=True):
    frontier={(0,e+2,3**(e+2)-1):''}
    out=[]
    for a in range(amax+1):
        seen=set();found=[];tower=[]
        stack=[(s,w,'',False) for s,w in frontier.items()]
        while stack:
            (i,k,nu),w,bw,tw=stack.pop()
            if (i,k,nu,tw) in seen: continue
            seen.add((i,k,nu,tw))
            if i+k>d+3: continue           # Phi=i+k never decreases backward; contact needs i+k<=d+3
            if k>=3 and i>=0 and nu==3**k-1 and (bw or a==0): tw=True
            c=contact(i,k,nu,d)
            if c:
                (tower if tw else found).append((c,w,bw,i,k)); continue
            m=3**k
            stack.append(((i+1,k,(2*nu)%m),w,bw+'D',tw))
            if k>=1 and nu%3==2:
                stack.append(((i+1,k-1,((2*nu-1)//3)%(m//3)),w,bw+'S',tw))
        out.append((found,tower,len(seen)))
        nf={}
        for (i,k,nu),w in frontier.items():
            m=3**k
            nf.setdefault((i-1,k,(nu*pow(2,-1,m))%m if k else 0),w+'E')
            nf.setdefault((i-1,k+1,((3*nu+1)*pow(2,-1,3*m))%(3*m)),w+'O')
        frontier=nf
    return out
if __name__=='__main__':
    amax=int(sys.argv[1])
    for x in sys.argv[2:]:
        d,e=map(int,x.split(','))
        r=census(d,e,amax)
        bound=(3.7095*e-2.7095*d-1.2)/6.42
        first=next((a for a in range(amax+1) if r[a][0]),None)
        ft=next((a for a in range(amax+1) if r[a][1]),None)
        print('d=%d e=%d bound=%.2f first_nontower_a=%s first_tower_a=%s counts(a:non/tower/states) %s'%(d,e,bound,first,ft,
              ' '.join('%d:%d/%d/%d'%(a,len(r[a][0]),len(r[a][1]),r[a][2]) for a in range(amax+1))),flush=True)
        if first is not None:
            for c in sorted(r[first][0],key=lambda c:len(c[2]))[:3]: print('    non-tower',c,flush=True)
        if ft is not None:
            for c in sorted(r[ft][1],key=lambda c:len(c[2]))[:2]: print('    tower',c,flush=True)
