import sys; sys.path.insert(0,"/private/tmp/claude-501/s/990722999094/scratchpad/pillock")
import sys
from fractions import Fraction as Fr
from g import *
def kstar(u2,n):   # k mod 2^n with 59+144k = u2 (2-adic rational, odd denominator)
    M=1<<(n+4)
    u=(u2.numerator*pow(u2.denominator,-1,M))%M
    assert (u-59)%16==0
    return ((u-59)//16*pow(9,-1,1<<n))%(1<<n)
def test(u2,name,ns=(12,16,20,24,30,40),tern=(0,1,2,3),cap=3000,fd=2):
    v2=(27*u2-1)/8
    print("germ",name,"u2=",u2,"v2=",v2)
    for n in ns:
        k=kstar(u2,n); row=[]
        for m in tern:
            s=(144<<n)*3**m; cl=0
            for i in range(3**m):
                if leaf(59+144*(k+(i<<n)),s,cap,fd) is not None: cl+=1
            row.append(f"3^{m}:{cl}/{3**m}")
        print("  n=%d k*=%d  closed ternary subcells: %s"%(n,k," ".join(row)),flush=True)
if __name__=="__main__":
    test(Fr(-13,9),"T^4=-1 (v=-5)")
    test(Fr(-7,27),"v=-1 control")
