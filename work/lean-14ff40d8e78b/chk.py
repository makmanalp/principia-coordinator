rows={0:(41,0,0,41,5,"01001",2,7),1:(61,1,0,61,6,"010101",3,5),2:(91,2,0,91,6,"010011",3,7),3:(136,3,1,407,9,"100110001",4,10),4:(68,3,1,203,7,"0110101",4,5),5:(34,3,1,101,7,"1000011",3,10),6:(17,3,0,17,3,"001",1,7),7:(25,4,0,25,4,"0011",2,5),8:(37,5,0,37,6,"010011",3,5),9:(55,6,0,55,6,"100001",2,10),10:(82,7,1,245,9,"010110101",5,5)}
def T(x): return x//2 if x%2==0 else (3*x+1)//2
def it(x,n):
    for _ in range(n): x=T(x)
    return x
K=196609
for r,(C,a,h,D,j,p,t,m) in rows.items():
    # word table check
    b=0
    for i,ch in enumerate(p):
        if ch=='1': b+=2**i*3**p[i+1:].count('1')
    assert p.count('1')==t and len(p)==j and 3**t*m-b==D, r
    assert D==3**h*C-h
    assert it(-41,r)==-C, r
    c=3+a+h-t
    q0=-(-(502-r)//11)
    for q in (q0,q0+1):
        N=7*q+c; d=N//2; H=11*q+r-2
        print(r,q,H, 243*K*2**(3*d)*3**(N%2) <= 144*2**H)
# full check for some H
import random
for H in range(500,520):
    q,r=divmod(H+2,11); C,a,h,D,j,p,t,m=rows[r]; A=3+7*q+a; N=A+h-t; d=N//2
    # find w odd with 3^(A+h) w = D mod 2^j and 2^H w = 17 mod 243
    for w in range(1,10**6,2):
        if (3**(A+h)*w-D)%2**j==0 and (2**H*w-17)%243==0: break
    k=(2**H*w-17)//243
    z=2**(3*d)*3**(N%2)*w-m
    assert z>0 and K*z<10+144*k and it(z,3*d+j)==it(27*2**(H+2)*w-41,H+2+j), H
print("ok")
