import sys, time
sys.set_int_max_str_digits(0)
a=list(map(int,open('cf.txt').read().split()))
mine=list(map(int,open('../code/cf74000.txt').read().split()))
print("terms",len(a),"; agrees with my certified 21660-term prefix:", a[:len(mine)]==mine)
B=10**100000
t=time.time()
qm,q=1,a[1]   # q_0, q_1
best=(-1,None); last_odd=None; n=1
while True:
    if n%2==1:
        if q>B: break
        last_odd=n
        if n+1<len(a) and a[n+1]+2>best[0]: best=(a[n+1]+2,n)
    n+=1
    if n>=len(a): break
    qm,q=q,a[n]*q+qm
print("last odd n with q_n<=10^100000:",last_odd,"; first odd n beyond:",n)
print("max a_{n+1}+2 over those:",best[0],"at n =",best[1],"(a_{n+1} =",best[0]-2,")  [%.0fs]"%(time.time()-t))
print("a_169725 =",a[169725],"index parity:","odd -> n=169724 even -> Lambda<0 side" if 169725%2 else "even")
top=sorted(range(1,len(a)),key=lambda i:-a[i])[:5]; print("top quotients:",[(i,a[i]) for i in top])
