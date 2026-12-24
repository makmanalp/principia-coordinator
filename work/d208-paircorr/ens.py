import subprocess, random, sys, statistics as st
m,k,l,win,n = sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4],int(sys.argv[5])
mode = sys.argv[6]  # indep | world | list:d1,d2
random.seed(208)
mm=int(m)
def run(u,v):
    out=subprocess.run(["./pc",m,str(k),str(l),win,str(u),str(v),"4"],capture_output=True,text=True).stdout
    r={}
    for line in out.splitlines():
        t=line.split()
        if line.startswith("   P ="): r["P/Pbar"]=float(t[7])
        elif t and t[0] in ("3","4","6","8","12") and len(t)==4: r["q"+t[0]]=float(t[3])
        elif line.startswith("max_t"): r["max"]=int(t[3])
        elif line.startswith("points"): r["org"]=(int(t[8]),int(t[10]),int(t[12]))
    return r
tw=[]
if mode=="indep":
    for _ in range(n):
        u=random.randrange(1,1<<k,2)
        while True:
            v=random.randrange(1,mm**l)
            if v%mm: break
        tw.append((u,v))
elif mode=="world":
    for _ in range(n):
        while True:
            d=random.randrange(1,(1<<k)*mm**l)
            if d%2 and d%mm: break
        tw.append((d,d))
else:
    for d in mode.split(":")[1].split(","):
        d=int(d); tw.append((d % (1<<k), d % (mm**l)))
res=[]
for u,v in tw:
    r=run(u,v); res.append(r)
    if mode.startswith("list"): print(u,v,r)
for key in ("P/Pbar","q3","q4","q6","q8","q12","max"):
    xs=[r[key] for r in res]
    print(f"{key}: mean {st.mean(xs):.4f} sd {st.pstdev(xs):.4f} min {min(xs):.4f} max {max(xs):.4f}")
