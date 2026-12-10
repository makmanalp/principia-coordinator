from math import gcd
def run(a,s,word):
    gates=[]
    for L in word:
        if L=='D': a,s=2*a,2*s
        elif L=='H':
            assert a%2==0 and s%2==0; a,s=a//2,s//2
        elif L=='O':
            assert a%2==1 and s%2==0; a,s=(3*a+1)//2,3*s//2
        elif L=='I':
            assert a%3==2 and s%3==0,(L,a,s); a,s=(2*a-1)//3,2*s//3
        elif L=='G':
            assert a%9==1 and s%9==0; gates.append((a,s)); a,s=9*a-1,9*s
    return a,s,gates
# k=148+288t, u=5+72k, v=101+1458k
u=(5+72*148,72*288); v=(101+1458*148,1458*288); B=(2*u[0],2*u[1])
eu=run(*u,'DDIDDDIDDGOOHHOH'); ev=run(*v,'OHHOHHIDDDDDIIDDD')
print('B',B,'u end',eu,'v end',ev[:2], 'equal',eu[:2]==ev[:2])
c=eu[2][0]; print('gate',c,'mod288',c[0]%288, c[1]%288,'c/B at t=0',c[0]/B[0],'slope ratio',c[1]/B[1])
print('L',2**11*3**7, 'K^7',17261**7)
# U classes: check each is 1 mod 9 and disjoint from F
U=[(46,144),(244,288),(28,288),(568,576),(91,144),(118,288),(82,288),(460,576)]
print([(r%9) for r,m in U], [ (r%16) for r,m in U])
# mixed point k = -17/243 mod 2^11, and its cell mod L needs ternary part too
k2=(-17*pow(243,-1,2**11))%2**11; print('k mod 2^11 at mixed point',k2, 'v+1 val', [((101+1458*(k2+2**11*j))+1) for j in range(1)])
