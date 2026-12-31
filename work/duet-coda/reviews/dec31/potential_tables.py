def run(G,C,rounds,num,den):
    def F(z):
        out={}
        for g in range(G):
            for c in range(C):
                p=(25,49) if c%2 else (35,35)
                best=None
                for t in (c,c+C):
                    s=0
                    for e in (0,1):
                        o=(t+e)%2; j=(g+o-e)%G
                        n_=3**o*t+o-3**j*e
                        s+=p[e]*z[(j,(n_//2)%C)]
                    best=s if best is None else max(best,s)
                out[(g,c)]=best
        return out
    z={(g,c):10**6 for g in range(G) for c in range(C)}
    for _ in range(rounds):
        f=F(z); z={k:-(-f[k]//70) for k in f}
    f=F(z)
    return sum(z.values()), min(70*num*z[k]-den*f[k] for k in z)
print('(8,16,16,259/250):',run(8,16,16,259,250))
print('(32,64,32,413/400):',run(32,64,32,413,400))
