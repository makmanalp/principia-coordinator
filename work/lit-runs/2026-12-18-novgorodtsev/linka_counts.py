# Own implementation from definitions. T(x)=x/2 (even), (3x+1)/2 (odd).
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def Tk(x,k):
    p=0
    for _ in range(k):
        if x&1: p+=1
        x=T(x)
    return x,p
# (1) Paper Sec 7: classes x mod 2^k with T^k x = T^k(9x-1) and odd-count diff (x minus 9x-1; x=25 has 3, 224 has 1) = 2
def paper(k):
    n=0
    for r in range(1,2**k+1):
        a,pa=Tk(r,k); b,pb=Tk(9*r-1,k)
        if a==b and pa-pb==2: n+=1
    return n
# (2) Note n-8762d60ee9: C=248306482+169869312j, A=165537586+113246208j; lower: T^41(C)=T^42(A), j mod 2^20
def note(N=2**20):
    low=0;sim=0
    for j in range(N):
        C=248306482+169869312*j; A=165537586+113246208*j
        lo = Tk(C,41)[0]==Tk(A,42)[0]
        up = Tk(9*C-1,28)[0]==Tk(9*A-1,29)[0]
        low+=lo; sim+=(lo and up)
    return low,sim
if __name__=="__main__":
    import sys
    for k in (6,9,12,16,20): print("paper C_%d ="%k, paper(k), flush=True)
    print("note lower,simultaneous =", note(), flush=True)
