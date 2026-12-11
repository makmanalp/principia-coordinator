# exact enumeration of S^0_L = {B=10 mod 144, size L+1 bits, 4B-1 live}, and Lean-faithful Fu, bu, au, test4
import sys
sys.path.insert(0,"<repo>/work/think-2d94ea18b658")
from t4 import forward,bank,search,test4,log2
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def live(n):
    x=n
    for f in range(n.bit_length()+1):
        if 0<x<n: return False
        x=T(x)
    return True
for L in map(int,sys.argv[1:]):
    lo=1<<L; hi=1<<(L+1)
    B=lo+((10-lo)%144); cnt=0; acc=0; fu=0; bu=0; au=0; r4=0
    while B<hi:
        if B%64==10 or True:
            n=4*B-1
            if n%64==39 and live(n):
                cnt+=1
                f=forward(B,9*B-1); b=bank(B,6*B-1); a=search(B,log2(B)+1,9*B-1)
                fu+=f; bu+=b; au+=a
                if f or b or a:
                    acc+=1
                    r4+= (not test4(B)[0])
        B+=144
    print('L',L,'|S0_L|',cnt,'Fu',fu,'bu',bu,'au',au,'any',acc,'of which still Residual4',r4,flush=True)
