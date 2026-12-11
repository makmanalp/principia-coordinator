import sys,random
sys.path.insert(0,"<repo>/work/think-2d94ea18b658")
from t4 import forward,bank,search,test4,log2,T
random.seed(11)
def live(n):
    x=n
    for f in range(n.bit_length()+1):
        if 0<x<n: return False
        x=T(x)
    return True
for L in map(int,sys.argv[2:]):
    c=fu=bu=au=t4=0
    for _ in range(int(sys.argv[1])):
        B=random.randrange(1<<L,1<<(L+1)); B+=(10-B)%144
        if B.bit_length()!=L+1 or not live(4*B-1): continue
        c+=1; fu+=forward(B,9*B-1); bu+=bank(B,6*B-1); au+=search(B,log2(B)+1,9*B-1); t4+=test4(B)[0]
    print('L',L,'row-0 live sampled',c,'Fu',fu,'bu',bu,'au',au,'test4 true',t4,flush=True)
