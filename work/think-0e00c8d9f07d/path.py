T=lambda x: x//2 if x%2==0 else (3*x+1)//2
y=19; path=[y]; ks=[]; kmin=3
for rnd in range(40):
    assert y%16==3 and y%3!=0
    k=kmin
    while (pow(2,k,27)*y)%27 not in (17,26): k+=1
    ks.append(k); kmin=k+1
    for j in range(1,k+1): path.append(y*2**j)
    z=y*2**k; assert (2*z-1)%3==0; w=(2*z-1)//3; assert w%16==5 and (2*w-1)%3==0
    w2=(2*w-1)//3; assert w2%3!=0
    path+= [w,w2]; y=w2
assert all(T(path[i+1])==path[i] for i in range(len(path)-1))
assert all(p%16 not in (7,9,10) and p%3!=0 for p in path)
print('ok',len(path),ks[:12], sorted(set(p%16 for p in path)))
