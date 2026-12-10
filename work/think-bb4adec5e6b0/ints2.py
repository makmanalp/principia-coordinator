# class-wise serving (generic chain) of the 2-adic points A = small positive integers, A = 5 mod 8
exec(open('xcheck.py').read().split('random.seed(1)')[0])
L=3000; un=[]; ex={}
for A in range(5,800,8):
    bits=[];u=A
    for t in range(L):
        bits.append(u&1); u=3*u//2 if u%2==0 else (u+1)//2
    ts=[(k,chain(bits,k)) for k in [7]+list(range(8,61,2))]
    g=[(t,k) for k,t in ts if t]
    if g: ex[A]=min(g)
    else: un.append(A)
print('integers A<800, A=5 mod 8:',len(range(5,800,8)),'; not served class-wise by k<=61, L<=3000:',un)
print({A:ex[A] for A in list(ex)[:12]})
