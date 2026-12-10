# class-wise serving (generic chain) of the 2-adic points A = small positive integers, A = 5 mod 8
exec(open('xcheck.py').read().split('random.seed(1)')[0])
L=1500; un=[]; ex={}
for A in range(5+8*10**6,5+8*10**6+8*300,8):
    bits=[];u=A
    for t in range(L):
        bits.append(u&1); u=3*u//2 if u%2==0 else (u+1)//2
    ts=[(k,chain(bits,k)) for k in [7]+list(range(8,61,2))]
    g=[(t,k) for k,t in ts if t]
    if g: ex[A]=min(g)
    else: un.append(A)
print('300 integers from 8000005, A=5 mod 8:',len(range(5+8*10**6,5+8*10**6+8*300,8)),'; not served class-wise by k<=61, L<=3000:',un)
print(len(ex),"served, e.g.",{A:ex[A] for A in list(ex)[:6]})
