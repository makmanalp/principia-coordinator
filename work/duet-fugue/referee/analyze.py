import sys
sys.set_int_max_str_digits(0)
from math import log10
a=list(map(int,open(sys.argv[1]).read().split()))
B=10**10499
# convergents p_n/q_n, index n from 0
p=[a[0], a[0]*a[1]+1]; q=[1, a[1]]
for n in range(2,len(a)):
    p.append(a[n]*p[-1]+p[-2]); q.append(a[n]*q[-1]+q[-2])
odd=[n for n in range(1,len(a)-1,2) if q[n]<=B]
print("last odd n with q_n<=10^10499:", odd[-1], " next odd q digits:", len(str(q[odd[-1]+2])))
best=max(odd,key=lambda n:a[n+1])
print("max a_{n+1}+2 over those odd n:", a[best+1]+2, "at n =",best, "a_{n+1} index",best+1, "q_n digits",len(str(q[best])))
# top quotients overall within certified range up to q<=1e10532-ish
top=sorted(range(1,len(a)),key=lambda i:-a[i])[:6]
print("largest quotients (index,value,parity of index):",[(i,a[i],'odd' if i%2 else 'even') for i in top])
# check also: does even-n side matter? list max a_{n+1} for even n with q_n<=B
ev=[n for n in range(0,len(a)-1,2) if q[n]<=B]
be=max(ev,key=lambda n:a[n+1]); print("even-n side max a_{n+1}:",a[be+1],"at n",be)
print("q_4311 digits",len(str(q[4311])), " q_20528 digits", len(str(q[20528])) if len(q)>20528 else None)
# spacing C6 inputs
print("q12,p12",q[12],p[12]," q13? ",q[13],p[13], "q14",q[14],p[14])
