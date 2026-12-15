# jl.py -- Dingus116. J_L profile at a small fixed threshold L: over off-diagonal cells (X != Y) with mu(X) nu(Y) > 0,
# the minimum, the m-weighted 5% quantile and the m-weighted median of R = p/(mu nu); plus the m-mass of empty cells.
import sys, array, struct
for fn in sys.argv[1:]:
    with open(fn,'rb') as f:
        k,L,N,nE=struct.unpack('4Q',f.read(32)); H=L//2
        mu=array.array('Q'); mu.frombytes(f.read(8*H)); nu=array.array('Q'); nu.frombytes(f.read(8*H))
        p=array.array('I'); p.frombytes(f.read(4*H*H))
    cells=[]; tm=0.0; zm=0.0; diag=sum(p[i*H+i] for i in range(H))
    for i in range(H):
        for j in range(H):
            if i==j or not mu[i] or not nu[j]: continue
            m=mu[i]/N*nu[j]/N; lam=nE*m; r=p[i*H+j]/lam; cells.append((r,m,i+H,j+H,p[i*H+j])); tm+=m
            if p[i*H+j]==0: zm+=m
    cells.sort(); acc=0; q05=q50=None
    for r,m,_,_,_ in cells:
        acc+=m
        if q05 is None and acc>=0.05*tm: q05=r
        if q50 is None and acc>=0.5*tm: q50=r
    mn=cells[0]
    print(f"k={k:2d} L={L:3d} E-={nE:9d} diag={diag/nE:.4f} cells={len(cells):4d} minR={mn[0]:.4f} at (X,Y)=({mn[2]},{mn[3]}) count {mn[4]}  q05={q05:.3f} median={q50:.3f} empty m-mass={zm/tm:.4f}")
