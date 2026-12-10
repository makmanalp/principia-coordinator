import random,sys
sys.argv=['x']; exec(open('xcheck.py').read().split('random.seed(1)')[0])
random.seed(5); L=400
cnt={}
for it in range(400):
    bits=[1,1,0]+[random.getrandbits(1) for _ in range(L-3)]
    ts=[chain(bits,k) for k in range(1,16)]
    for j in range(1,15):
        a,b=ts[j-1],ts[j]
        key=(j,j+1,'same' if a==b else ('both' if a and b else 'diff'))
        if a or b: cnt[key]=cnt.get(key,0)+1
    if it<6: print(ts)
print(sorted(cnt.items()))
