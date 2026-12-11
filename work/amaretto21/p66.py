a=49191317529892137642; N=2**66
Bs,Bt=82+288*a,288*N
cs,ct=452984832*Bs+11847635506, 452984832*Bt
assert (cs-82)%288==0 and ct%288==0
p,q=(cs-82)//288, ct//288
print('hc',p,q); print('B',Bs,Bt); print('c',cs,ct)
T=lambda n: n//2 if n%2==0 else (3*n+1)//2
def it(n,k):
    for _ in range(k): n=T(n)
    return n
for z in range(5):
    B=Bs+Bt*z; c=cs+ct*z
    assert it(B,48)==it(c,72) and it(9*B-1,71)==it(9*c-1,95), z
print('arms ok')
print('hres',a%131072,'hcres',p%131072, 'gate',cs%1207959552,ct%1207959552, 1881969202%1207959552)
print('m2304',cs%2304,ct%2304,'m9437184',cs%9437184,ct%9437184)
print('3h+2',(3*a+2)%N, 3*N%N, a%2)
for x in (43690,112087):
    print(x,(46+162*x)%64,(56+216*x)%128)
print('lt', cs< 2**30*Bs, ct<=2**30*Bt)
