# Exact-integer replay of the uniform free step.
# Claim: W odd, 3^H W % 4 == 3  =>  T^(H+2)(2^H W - 1) == T^(H+3)(2^(H+1) W - 1) == (3^(H+1) W - 1)/4
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def it(n,k):
    for _ in range(k): n=T(n)
    return n
bad=0; tot=0
for H in range(0,41):
    for W in range(1,4001,2):
        if (3**H*W)%4!=3: continue
        tot+=1
        a=it(2**H*W-1,H+2); b=it(2**(H+1)*W-1,H+3)
        if not (a==b==(3**(H+1)*W-1)//4): bad+=1
print("free step: tested",tot,"failures",bad)
# even W: 2^H (2V) - 1 == 2^(H+1) V - 1 (trivial). Residual form: W odd, 3^H W %4==1: T^(H+2)(2^H W -1) == (3^H W -1)/4
bad=0;tot=0
for H in range(0,41):
    for W in range(1,4001,2):
        if (3**H*W)%4!=1: continue
        tot+=1
        if it(2**H*W-1,H+2)!=(3**H*W-1)//4: bad+=1
print("residual form: tested",tot,"failures",bad)
