# Ray 0 of the paper request list: source n = 615+576t, parent B = 154+144t (n = 4B-1).
# Count parents live at fuel = c*size(n) for several c, and the largest first-drop time.
import sys
T=int(sys.argv[1])
cs=[1,2,3,4,6,8]
cnt={c:0 for c in cs}; worst=(0,0,0)
for t in range(T):
    n=615+576*t; x=n; j=0; L=n.bit_length()
    while True:
        if x<n and j>0: break
        x = x>>1 if x&1==0 else (3*x+1)>>1
        j+=1
    # drops n f n true iff some iterate j<=f is < n ; first such j
    for c in cs:
        if j>c*L: cnt[c]+=1
    if j/L>worst[0]: worst=(j/L,n,j)
print("T",T,"max n",615+576*(T-1))
for c in cs: print("fuel=%d*size: live parents %d (%.3e of ray)"%(c,cnt[c],cnt[c]/T))
print("largest first-drop/size ratio %.3f at source n=%d (first drop at step %d)"%worst)
