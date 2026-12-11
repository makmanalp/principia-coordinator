# Continuation of Goober10's h2c.py: classes mod 2187 after the first SKIP in the same order (best landed coverage first).
# usage: h2c2.py part nparts cap outfile perclass_seconds mmax skip
import sys, time, pickle
sys.path.insert(0,'<repo>/work/think-6e216d6dc7b2')
import h2s
R=((6.0,20000),(14.0,80000),(20.0,150000))
if __name__=="__main__":
    part,nparts=int(sys.argv[1]),int(sys.argv[2]); cap=float(sys.argv[3]); out=open(sys.argv[4],'a'); per=float(sys.argv[5]); mmax=int(sys.argv[6]); skip=int(sys.argv[7])
    cnt=pickle.load(open('<repo>/work/think-6e216d6dc7b2/cnt.pkl','rb'))
    order=sorted((r for r in range(2187) if cnt[r]<768 and r!=625),key=lambda r:-cnt[r])[skip:]
    t0=time.time(); done=0
    for idx,r in enumerate(order):
        if idx%nparts!=part: continue
        if time.time()-t0>cap: break
        tc=time.time(); stack=[(r,2187)]; nl=0; opens=[]; lines=[]
        while stack:
            seed,period=stack.pop()
            if time.time()-tc>per: opens.append((seed,period)); continue
            w=h2s.attempt(seed,period,R)
            if w is not None: nl+=1; lines.append(f"CLOSED {seed} {period} | {w[0]} | {w[1]}")
            elif period<2187<<mmax: stack.extend((seed+i*period,2*period) for i in (1,0))
            else: opens.append((seed,period))
        for l in lines: print(l,file=out)
        for s,p in opens: print("OPEN",s,p,file=out)
        done+=1
        print("CLASS",r,"FULL" if not opens else "PARTIAL",nl,len(opens),f"landed={cnt[r]}/768 t={time.time()-t0:.0f}s done={done}",file=out,flush=True)
    print("END",done,f"t={time.time()-t0:.0f}s",file=out,flush=True)
