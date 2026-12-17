import math, sys, time
sys.argv=['x']; exec(open('e2.py').read().split("for (k,m) in [(27,17)")[0])
def run(pairs, lim):
    for (k,m) in pairs:
        D=2**k-3**m
        divs,ps=small_divisors(D,lim=lim,plim=60000)
        C=math.comb(k,m)
        for M in divs:
            if M<5: continue
            d=dist(k,m,M)
            f=[x*M/C-1 for x in d]
            rank=sorted(f).index(f[0])
            print("k=%d m=%d sgnD=%+d M=%d  log2(C/M)=%.1f  dev0=%+.3e  maxabs=%.3e  rank0=%d/%d  unhit=%d"%(k,m,1 if D>0 else -1,M,math.log2(C/M),f[0],max(abs(x) for x in f),rank,M,sum(1 for x in d if x==0)))
# scan many (k,m) near critical line, both signs
pairs=[]
for m in range(5,45):
    for k in (math.floor(m*math.log2(3)), math.ceil(m*math.log2(3)), math.ceil(m*math.log2(3))+1):
        pairs.append((k,m))
run(pairs, 400)
