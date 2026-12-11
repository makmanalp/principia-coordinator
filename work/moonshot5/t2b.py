# T2b: integer replay of self-return helpers on random real H1 callers; T1d: loop centres inside the top R1 gate classes.
import random, pickle
from fractions import Fraction as F
def T(n): return n//2 if n%2==0 else (3*n+1)//2
random.seed(11); NS=400000; hits=0; hits_even=0; callers=0; clocks={}; ex=[]
for _ in range(NS):
    h=2*random.getrandbits(70); B=82+288*h; x,y=B,9*B-1; found=False
    for t in range(1,33):
        x,y=T(x),T(y)
        if x==y: break
        if x%288==82 and y==9*x-1 and x<B:
            hits+=1; clocks[t]=clocks.get(t,0)+1
            hp=(x-82)//288
            if hp%2==0: hits_even+=1
            if not found: callers+=1; found=True
            if len(ex)<3: ex.append((h,t,hp))
print("samples",NS,"self-return events (c=T^t B caller, T^t(9B-1)=9c-1, c<B, t<=32):",hits,"callers with one:",callers,"with h' even:",hits_even)
print("rate per caller: %.2e ; h' even: %.2e"%(hits/NS,hits_even/NS)); print("clocks",sorted(clocks.items())); print("examples (h,t,h')",ex)
centres=pickle.load(open("centres.pkl","rb"))
M=663552; cnt={157330:0,599698:0}; n3=0
for h in centres:
    B=82+288*h
    if B.denominator%3==0: continue
    n3+=1
    r=(B.numerator*pow(B.denominator,-1,M))%M
    if r in cnt: cnt[r]+=1
print("loop centres with 3-adically integral B:",n3,"of",len(centres),"; in top R1 gate classes:",cnt)
