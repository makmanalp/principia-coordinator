# python3 -I tables.py p e f outprefix : lookup tables for anton's power-mean recipe (own code)
import sys
p=int(sys.argv[1]); e=int(sys.argv[2]); f=int(sys.argv[3]); out=sys.argv[4]
K=10**8; G=2**16
def iroot_floor(n,k):
    if n<2: return n
    x=1<<((n.bit_length()+k-1)//k)
    while True:
        y=((k-1)*x+n//x**(k-1))//k
        if y>=x: break
        x=y
    while x**k>n: x-=1
    while (x+1)**k<=n: x+=1
    return x
# c_a = greatest c with 2^(a e) c^f <= 3^e K^f
ca=[]
for a in range(1,19):
    c=iroot_floor((3**e*K**f)//(2**(a*e)),f)
    while 2**(a*e)*(c+1)**f<=3**e*K**f: c+=1
    while 2**(a*e)*c**f>3**e*K**f: c-=1
    assert 2**(a*e)*c**f<=3**e*K**f<2**(a*e)*(c+1)**f
    ca.append(c)
Gp1=G**(p-1)
T=[-(-(i**p)//Gp1) for i in range(G+1)]   # ceil(i^p/G^(p-1))
top=3*G**(p+1)
Q=[]
for m in range(G,3*G+1):
    q=iroot_floor(top//m,p)
    assert m*q**p<=top<m*(q+1)**p
    Q.append(q)
with open(out,'w') as fh:
    fh.write(' '.join(map(str,ca))+'\n'); fh.write(' '.join(map(str,T))+'\n'); fh.write(' '.join(map(str,Q))+'\n')
print('ca',ca[:4],'...',ca[-1],'T[G]',T[G],'Q[0]',Q[0],'Q[-1]',Q[-1])
