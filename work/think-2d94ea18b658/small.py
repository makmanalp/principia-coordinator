# exact Lean-faithful test4 on small refined members (q=17: B = C0 mod 3^17), several h.  data only
import sys,time
sys.argv=[sys.argv[0],'17']
exec(open('<repo>/work/think-2d94ea18b658/family.py').read().split("for q in [int(a)")[0])
q=17; h=1; n=0
while n<8:
    h,w=member(q,h); t=2**h*w; B=(8192*t-34)//3; C=(2**25*t-331858)//3**9
    t0=time.time(); r=test4(B)
    print('q',q,'h',h,'log2B',log2(B),'B in S',inS(B),'C in S',inS(C),'test4',r[0],'old',r[1],'flags',[k for k in r[2] if r[2][k]],'%.1fs'%(time.time()-t0),flush=True)
    h+=1; n+=1
