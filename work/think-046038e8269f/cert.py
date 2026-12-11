# Print the affine certificate of a two-sided word: the form after every run of equal moves.
import sys, os, itertools
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import verify
from verify import *
def trace(s,word,label):
    i,c,e=s; print(f"  {label} start: 2^{i}*3^{c}*z + {e}")
    for m,grp in itertools.groupby(word):
        k=len(list(grp))
        for _ in range(k):
            if m=='F':
                if e%2==0: i,e=i-1,e//2
                else: i,c,e=i-1,c+1,(3*e+1)//2
            elif m=='E': i,e=i+1,2*e
            elif m=='O': i,c,e=i+1,c-1,(2*e-1)//3
            elif m=='N': c,e=c-2,(e+1)//9
            elif m=='U': c,e=c+2,9*e-1
        print(f"  {m}{k}: 2^{i}*3^{c}*z + {e}"+(f"   [site n={'this' if m=='N' else 'previous'} form, n mod 1152 = {(e if m=='N' else (e+1)//9)%1152}, W coef {coef_form(i,c if m=='N' else c-2,e if m=='N' else (e+1)//9)[0]}]" if m in 'NU' else ""))
    return (i,c,e)
row=sys.argv[1]; a=int(sys.argv[2]); wB=parse(sys.argv[3]); w9=parse(sys.argv[4]); res=int(sys.argv[5]) if len(sys.argv)>5 else 1
if row=='224': verify.C0=3
D={'303':D303,'314':D314,'224':D224}[row]; C0=verify.C0
r0,tar,x,y,sites=affine(D,a,wB,w9,'meet',res)
print(f"row {row}: B = 2^{a}*3^{C0}*z + {r0}, z>=0;  W(B) = {tar}*B;  B mod 2^{a} = {r0%(1<<a)}, B mod {3**C0} = {res}")
ex=trace((a,C0,r0),wB,"B"); ey=trace((a,C0+2,9*r0-1),w9,"9B-1"); assert ex==ey
for z in list(range(200))+[10**40+7,2**300+1]: concrete(D,a,wB,w9,z,'meet',res)
print("  ends equal; concrete replay OK")
