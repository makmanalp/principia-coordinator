def T(x): return x//2 if x%2==0 else (3*x+1)//2
def v2(x): return (x & -x).bit_length()-1
hits=[]; best=(0,0,0)
for h in range(3,3001):
    z=3**h-1; x=z; s=0
    while 5*x>=z: x=T(x); s+=1
    m=2**h-1; j=0
    while 10*(m<<j) < z: j+=1
    if x==(m<<j): hits.append(h)
    r=v2(x)/j if j else 0
    if r>best[0]: best=(r,h,v2(x))
print('h in [3,3000]: exact first-entry hits:',hits)
print('max v2(first entry)/required j:',best)
mx=(0,0,0)
for h in range(50,3001):
    z=3**h-1; x=z
    while 5*x>=z: x=T(x)
    m=2**h-1; j=0
    while 10*(m<<j) < z: j+=1
    if v2(x)>mx[0]: mx=(v2(x),h,j)
print('h in [50,3000]: largest v2 at first entry (v2,h,required j):',mx)
