# exact Lean-faithful test4 on refined members at jump levels q (minimal h under (S)).  data only
import sys,time
qs=[int(a) for a in sys.argv[1:]]
sys.argv=[sys.argv[0],str(max(qs))]
exec(open('<repo>/work/think-2d94ea18b658/family.py').read().split("for q in [int(a)")[0].replace("print(","(lambda *a,**k:None)("))
for q in qs:
    if not d0[q]>d0[q-1]: continue
    h,w=member(q); t=2**h*w; B=(8192*t-34)//3; C=(2**25*t-331858)//3**9
    t0=time.time(); r=test4(B)
    print('q',q,'h',h,'log2B',log2(B),'B in S',inS(B),'C in S',inS(C),'test4',r[0],'old',r[1],'flags',[k for k in r[2] if r[2][k]],'%.1fs'%(time.time()-t0),flush=True)
