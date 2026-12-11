# Survey of the whole height-two row by ternary class: for each q mod 2187 class (in shuffled order, split over processes),
# dyadic split game with cheap attempts.  Lines: CLOSED seed period | wB | w9 ; OPEN seed period ; CLASS r status leaves opens
# usage: h2s.py part nparts cap outfile [mmax=10] [maxattempts=80]
import sys, time, random
sys.path.insert(0,'<repo>/work/think-6e216d6dc7b2')
from h2g import H2G, concrete_g, word, rl
def attempt(seed,period,rounds=((6.0,20000),)):
    for sl,mn in rounds:
        res=H2G(seed,period).search(sl,mn)
        if res[0]=='meet':
            wB,w9=word(res[1]),word(res[2])
            concrete_g(seed,period,wB,w9,list(range(24))+[random.getrandbits(b) for b in (64,300) for _ in range(3)])
            return rl(res[1]),rl(res[2])
    return None
if __name__=="__main__":
    part,nparts=int(sys.argv[1]),int(sys.argv[2]); cap=float(sys.argv[3]); out=open(sys.argv[4],'a')
    mmax=int(sys.argv[5]) if len(sys.argv)>5 else 10; maxatt=int(sys.argv[6]) if len(sys.argv)>6 else 80
    t0=time.time()
    pre={}
    if part==0:   # ternary pre-pass at 243 written by part 0 only
        pass
    order=list(range(2187)); random.Random(7).shuffle(order)
    done=0
    for idx,r in enumerate(order):
        if idx%nparts!=part: continue
        if time.time()-t0>cap: break
        stack=[(r,2187)]; natt=0; nl=0; opens=[]
        while stack:
            seed,period=stack.pop()
            if natt>=maxatt: opens.append((seed,period)); continue
            natt+=1; w=attempt(seed,period)
            if w is not None:
                nl+=1; print("CLOSED",seed,period,"|",w[0],"|",w[1],file=out,flush=True)
            elif period<2187<<mmax: stack.extend((seed+i*period,2*period) for i in (1,0))
            else: opens.append((seed,period))
        for s,p in opens: print("OPEN",s,p,file=out,flush=True)
        done+=1
        print("CLASS",r,"FULL" if not opens else "PARTIAL",nl,len(opens),f"t={time.time()-t0:.0f}s done={done}",file=out,flush=True)
    print("END",done,f"t={time.time()-t0:.0f}s",file=out,flush=True)
