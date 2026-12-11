# One-link certificates of the landed D1 format, for each H:
#   U = u0 + 2^s t, 3 !| U, h > H, T^s(U) = T(W) = (3W+1)/2, T^s(3^h U - 1) = (3^H W - 1)/2.
# Equivalent affine condition: 2*b+1 == 3^(H-1)*(2*a-1) and h+j' == H-1+j,
# where T^s(U) = a + 3^j t and T^s(3^h U - 1) = b + 3^(h+j') t.
# Reports, per H and per budget S, the share of odd units W (3 !| W) covered, split by free / residual half.
import sys, time
S=int(sys.argv[1]); HS=[int(x) for x in sys.argv[2].split(',')]; DH=int(sys.argv[3]); JMAX=11
out=open(sys.argv[4],'a')
def log(*a):
    print(*a,file=out); out.flush()
for H in HS:
    t0=time.time()
    certs=[]  # (s,h,j,W0,mod) : W = W0 + mod*k
    K=3**(H-1)
    for h in range(H+1,H+1+DH):
        # stack: (s,u0,a,j,b,jp)
        stack=[(0,0,0,0,-1,0)]
        while stack:
            s,u0,a,j,b,jp=stack.pop()
            if s>=1 and j>=1 and h+jp==H-1+j and 2*b+1==K*(2*a-1) and (2*a-1)%3==0 and j<=JMAX:
                # W = (2a-1)/3 + 2*3^(j-1) t ; U = u0 + 2^s t ; t mod 3 classes
                for e in range(3):
                    U=u0+(1<<s)*e
                    Wv=(2*a-1)//3+2*3**(j-1)*e
                    if U%3!=0 and Wv%3!=0:
                        certs.append((s,h,j,Wv%(2*3**j),2*3**j))
            if s==S: continue
            for e in (0,1):
                a2=a+3**j*e; b2=b+3**(h+jp)*e; u2=u0+(e<<s)
                if a2%2==0: a3,j3=a2//2,j
                else: a3,j3=(3*a2+1)//2,j+1
                if b2%2==0: b3,jp3=b2//2,jp
                else: b3,jp3=(3*b2+1)//2,jp+1
                stack.append((s+1,u2,a3,j3,b3,jp3))
    # coverage
    M=2*3**JMAX
    for Sb in sorted(set([8,12,16,20,S])):
        if Sb>S: continue
        cov=bytearray(M)
        for (s,h,j,w0,m) in certs:
            if s<=Sb:
                for x in range(w0,M,m): cov[x]=1
        tot=[0,0]; c=[0,0]
        for w in range(1,M,2):
            if w%3==0: continue
            fr = 0 if (3**H*w)%4==3 else 1
            tot[fr]+=1; c[fr]+=cov[w]
        log(f"H={H} S<={Sb} certs={sum(1 for x in certs if x[0]<=Sb)} cover_free_half={c[0]/tot[0]:.4f} cover_residual_half={c[1]/tot[1]:.4f} all={(c[0]+c[1])/(tot[0]+tot[1]):.4f}")
    log(f"H={H} done in {time.time()-t0:.0f}s; smallest certs: {sorted(certs)[:6]}")
