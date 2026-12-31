def T(x): return x//2 if x%2==0 else (3*x+1)//2
def v2(x):
    n=0
    while x%2==0: x//=2; n+=1
    return n
for h in (813,2157):
    z=3**h-1; x=z; s=0
    while 5*x>=z: x=T(x); s+=1
    # required: 2^j(2^h-1) in [z/10, z/5)
    m=2**h-1; j=0
    while 10*(m<<j) < z: j+=1
    ok = 10*(m<<j)>=z and 5*(m<<j)<z
    print(h,'first below z/5 at step',s,'v2=',v2(x),'in [z/10,z/5):',10*x>=z,'| required j=',j,'(valid',ok,') equal?',x==(m<<j))
print('1/sqrt(17)=',17**-0.5)
