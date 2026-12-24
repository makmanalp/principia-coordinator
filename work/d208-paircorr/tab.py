import sys,math,re
for f in sys.argv[1:]:
    t=open(f).read()
    if 'max_t' not in t: print(f,'incomplete'); continue
    h=re.search(r'k=(\d+) l=(\d+).*\|A\|=(\d+) \|B\|=(\d+) \|E\|=(\d+).*lam=([\d.]+)',t)
    k,l,nA,nB,nE,lam=int(h[1]),int(h[2]),int(h[3]),int(h[4]),int(h[5]),float(h[6])
    P=int(re.search(r'P = 2F_2 = (\d+)',t)[1]); pb=float(re.search(r'P/Pbar = ([\d.]+)',t)[1])
    q={int(m[1]):float(m[2]) for m in re.finditer(r'^(\d+)  \S+  \S+  ([\d.]+)$',t,re.M)}
    mx=int(re.search(r'max_t N\(t\) = (\d+)',t)[1])
    # Poisson expected max
    pm=math.exp(-lam); tail=1.0; m=1; cdf=0.0
    probs=[]; j=0
    while True:
        cdf+=pm; j+=1; pm*=lam/j
        if nE*(1-cdf)<1: break
    org=re.search(r'origin counts \[0,X\) (\d+) \[X,2X\) (\d+)',t)
    X=2**k
    print(f"({k},{l}) |A|={nA} |B|={nB} lam={lam:.3f} P={P} P/Pbar={pb:.4f} logP/logX={math.log(P)/math.log(X):.4f} q3={q[3]:.3f} q4={q[4]:.3f} q8={q[8]:.3f} q12={q[12]:.3f} max={mx} Poisson-max~{j} origin={org[1]},{org[2]}")
