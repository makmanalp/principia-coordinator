# Continue a Cheap7 split tree from the OPEN cylinders of an earlier tree file.
# usage: cont.py H amax R maxn slack cap_seconds infile outfile forbid [shard k n]
import sys, time, collections
sys.path.insert(0,'<repo>/work/think-f687677000f0')
import g7
H=int(sys.argv[1]); amax=int(sys.argv[2]); R=int(sys.argv[3]); maxn=int(sys.argv[4]); slack=float(sys.argv[5]); cap=float(sys.argv[6])
inf=sys.argv[7]; out=open(sys.argv[8],'a')
for t in sys.argv[9].split(','):
    if ':' in t:
        x,y=t.split(':'); g7.FORBID.add((x,int(y)))
k,n=(int(sys.argv[10]),int(sys.argv[11])) if len(sys.argv)>11 else (0,1)
opens=[(int(l.split()[1]),int(l.split()[2])) for l in open(inf) if l.startswith('OPEN')]
opens.sort()
opens=[o for j,o in enumerate(opens) if j%n==k]
q=collections.deque(opens); t0=time.time(); nc=0; nt=0
while q:
    if time.time()-t0>cap: break
    a,r=q.popleft(); nt+=1
    w=g7.attempt(a,r,H,R,maxn,slack)
    if w is None:
        if a>=amax: print("OPEN",a,r,"RESIST",file=out,flush=True)
        else: q.append((a+1,r)); q.append((a+1,r+(1<<a)*9))
    else:
        nc+=1; print("CLOSED",a,r,"|",w[0],"|",w[1],"|",w[2],file=out,flush=True)
    if nt%10==0: print(f"PROG tried {nt} closed {nc} queue {len(q)} depth {a} t={time.time()-t0:.0f}s",file=out,flush=True)
for (a,r) in q: print("OPEN",a,r,file=out,flush=True)
print(f"END tried {nt} closed {nc} left {len(q)} t={time.time()-t0:.0f}s",file=out,flush=True)
