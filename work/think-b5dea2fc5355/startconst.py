# Start constants for Forward_d => tower down-shift (decoded from startEven/startFour/startEight).
# v = 2^A u - k.  Arms 2^(d+2) v - 1 and 2^(d+6) v - 1.  After the odd runs the constants are
# -(1 + 3^(d+2) k) and -(1 + 3^(d+6) k); both must reach -1 under T, i.e. x -> x/2 | (3x-1)/2 reaches 1.
# Height shift of the resulting rule tau(u,h1) => tau(u,h2): 4 - e2 + e1 (e = halvings on the way to 1).
def S_halvings(x,cap=5000):
    e=0
    for _ in range(cap):
        if x==1: return e
        if x%2==0: x//=2; e+=1
        else: x=(3*x-1)//2
    return None
for d,k in ((1,17),(2,7),(3,169)):
    e1=S_halvings(1+3**(d+2)*k); e2=S_halvings(1+3**(d+6)*k)
    print("landed d=%d k=%d halvings %s %s shift %s"%(d,k,e1,e2,4-e2+e1))
for d in range(1,13):
    found=[]
    k=1
    while len(found)<1 and k<200000:
        e1=S_halvings(1+3**(d+2)*k)
        if e1 is not None:
            e2=S_halvings(1+3**(d+6)*k)
            if e2 is not None and (4-e2+e1)%2==1 and 4-e2+e1<0: found.append((k,4-e2+e1))
        k+=1
    print("d=%d smallest k with both arms reaching -1 and odd negative shift:"%d,found)
