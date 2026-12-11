def T(n): return n//2 if n%2==0 else (3*n+1)//2
def it(n,k):
    for _ in range(k): n=T(n)
    return n
# (1) free link: v=2^a m, 3^a m = 3 mod 4  =>  T^(a+4)(4v-1) = T^(a+5)(8v-1)
bad=0;cnt=0
for v in range(1,200001):
    a=(v&-v).bit_length()-1; m=v>>a
    if (3**a*m)%4==3:
        cnt+=1
        if it(4*v-1,a+4)!=it(8*v-1,a+5): bad+=1
print("free links",cnt,"failures",bad)
# (2) row 224: B=244+288K: T^3(9B/2-1)=T^4(9B-1)
print("row224 halving failures", sum(1 for K in range(3000) if it(9*(122+144*K)-1,3)!=it(9*(244+288*K)-1,4)))
# rows 303/314 doubling: T^?(9B-1) vs 18B-1 : G(B) merges => Q(2B)<->Q(B); find offsets on samples
for name,B in (("314",lambda H:82+288*H),):
    for i in range(1,12):
        if all(it(9*B(H)-1,i)==it(18*B(H)-1,i+1) for H in range(2000)): print(name,"T^%d(9B-1)=T^%d(18B-1)"%(i,i+1)); break
# (3) G(2q) <-> G(3q)
print("lemma3 failures", sum(1 for q in range(1,5000) if T(8*q-1)!=12*q-1 or T(16*q-1)!=24*q-1))
