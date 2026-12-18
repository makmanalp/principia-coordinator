import importlib.util,sys,io,contextlib
def T(n): return n >> 1 if n % 2 == 0 else (3*n+1) >> 1
def run(h, a, d):
    for _ in range(h):
        if d % 2: return None
        a, d = (a//2, d//2) if a % 2 == 0 else ((3*a+1)//2, 3*(d//2))
    return a, d
CLS=[(7,15077155,24),(7,630563,20),(8,9674531,24),(11,960575691,30),(12,159834727,29),(13,1684451579,31),(14,13284405127795279,55),(16,756949867087639,50),(17,183271732539,41),(18,413341942619,41)]
for h,R,s in CLS:
    m=(h-2)//2; a=3**m; M=2**s; inv=pow(a,-1,M); wr=inv*R%M; N=2**h; NM=N*M
    c=(N*wr-17)*pow(243,-1,NM)%NM; n=h+4+s
    r1=run(n,10+144*c,144*NM); r2=run(n,89+1296*c,1296*NM)
    print(h,s,R,"n",n,"m",m,"inv",inv,"wr",wr,"c",c,"r1",r1,"ok",r1==r2 and r1 is not None, "slope/NM", r1 and r1[1]/NM)
out=[]
for h,R,s in CLS[1:]:
    m=(h-2)//2; a=3**m; M=2**s; inv=pow(a,-1,M); wr=inv*R%M; N=2**h; NM=N*M
    c=(N*wr-17)*pow(243,-1,NM)%NM; n=h+4+s; x,y=run(n,10+144*c,144*NM)
    D="(by decide +kernel)"
    out.append(f"""/-- Cell `h = {h}`: the arms merge after `{n}` shortcut steps on the class `3^{m} w ≡ {R} (mod 2^{s})`. -/
theorem tower_merge_{h} (w k : ℕ) (cell : 243*k + 17 = 2^{h} * w)
    (cls : (3^{m} * w) % 2^{s} = {R}) :
    shortcutStep^[{n}] (10 + 144*k) = shortcutStep^[{n}] (9*(10 + 144*k) - 1) :=
  SameCofactorCashTwentyOneMerge.merge_of_words {n} k (2^{h}*2^{s}) {c} {x} {y}
    (SameCofactorCashTwentyOneShallow.k_class_gen k w {wr} {c} (2^{h}) (2^{s}) cell
      (SameCofactorCashTwentyOneShallow.w_class (3^{m}) w {R} {inv} {wr} (2^{s}) cls
        {D} {D} {D})
      {D} {D} {D})
    {D} {D}
""")
open('<repo>/work/tower21-low/lean/d5.lean.part','w').write("\n".join(out))
