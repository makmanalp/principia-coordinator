import sys, subprocess, re
from fractions import Fraction
W="<repo>/work/think-f687677000f0/"
def sh(*a): return subprocess.run(["python3","-I"]+list(a),capture_output=True,text=True,cwd=W)
def prep(H,src,forbid):
    full=W+f"h{H}_final.out"
    open(full,'w').write(sh("complete.py",str(H),src).stdout)
    lv=sh("leaves.py",str(H),full,"1",W+f"h{H}_leaves.lean"); assert lv.returncode==0,lv.stderr
    cv=sh("cert7.py",str(H),"30",full,forbid); assert cv.returncode==0,cv.stderr
    return lv.stdout.strip(),cv.stdout.strip(),full
def table(H,full):
    a0=H+3; cl={}; op=[]
    for l in open(full):
        h=l.split()
        if h[0]=='CLOSED': cl[int(h[1])]=cl.get(int(h[1]),0)+1
        elif h[0]=='OPEN': op.append((int(h[1]),int(h[2])))
    rows=[]; cum=Fraction(0)
    for a in sorted(cl):
        cum+=Fraction(cl[a],2**(a-a0)); rows.append(f"| $2^{{{a-5}}}$ | {cl[a]} | {cum} | {float(cum):.5f} |")
    return rows,op,cum
out={}
for H,src,fb in ((6,"g6s.out","303:6,303:5,224:6"),(7,"g7s.out","303:6,303:5,224:6,224:7")):
    lv,cv,full=prep(H,src,fb); rows,op,cum=table(H,full)
    out[H]=(lv,cv,rows,op,cum)
    print(f"=== H{H}\n{lv}\n{cv.splitlines()[0]}\n{cv.splitlines()[1]}"); print("\n".join(rows)); print("open:",len(op))
import json
json.dump({str(H):{"lv":o[0],"cv":o[1],"rows":o[2],"op":o[3],"cum":str(o[4])} for H,o in out.items()},open(W+"summary.json","w"))
