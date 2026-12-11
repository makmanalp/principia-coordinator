#!/usr/bin/env python3
"""Gate-relay test on row 0 (exact integers).
Row 0: parent B=10+144t, source n=4B-1=39+576t. Live: T^j(n)>=n for 1<=j<=bits(n).
For each live n, look for a smaller live row-0 source y whose T-orbit meets the orbit of n
(clocks <= CF*bits).  Then P(9B-1) <-> P(n) <-> P(y) <-> [gate Q(c), c=(y+1)/4<B, c in S] P(c).
Reports the share of live n with such a relay, and whether c and B then pay (reach <= B/K).
"""
import sys
K=196609
def T(x): return x>>1 if x&1==0 else (3*x+1)>>1
def live(n):
    x=n
    for _ in range(n.bit_length()):
        x=T(x)
        if x<n: return False
    return True
def pays(x,cap,fuel):
    for j in range(fuel+1):
        if x<=cap: return j
        x=T(x)
    return None
def main(lo,hi,CF):
    seen={}   # value -> (source, clock)
    stats={}
    t0=(max(lo,39)-39+575)//576
    n=39+576*t0
    nlive=0; rel=0; relH=0; full=0; fullH=0; lowH=0
    ex=[]
    while n<hi:
        if live(n):
            nlive+=1
            L=n.bit_length(); B=(n+1)//4
            x=n; hit=None
            orb=[]
            for j in range(CF*L+1):
                if x in seen:
                    hit=(seen[x],j); break
                orb.append((x,j))
                x=T(x)
            for (v,j) in orb: seen[v]=(n,j)
            if n>=(1<<lo2):
                lw=pays(B,B//K,B.bit_length()+1)
                if lw is not None: lowH+=1
                if hit:
                    (y,i),j=hit
                    rel+=1
                    c=(y+1)//4
                    inH = j<=L and i<=y.bit_length()
                    if inH: relH+=1
                    pc=pays(c,B//K,10**4)
                    pcH=pays(c,B//K,B.bit_length()+1)
                    if pcH is not None and lw is not None and inH: fullH+=1
                    if len(ex)<12: ex.append((n,B,y,c,j,i,pc,lw))
        n+=576
    print(f"range [{lo2},{hi}) live row-0 sources: {nlive} (counted {sum(1 for _ in [0])})")
    return nlive,rel,relH,fullH,lowH,ex
if __name__=="__main__":
    hi=int(sys.argv[1]); lo2=int(sys.argv[2]); CF=int(sys.argv[3]) if len(sys.argv)>3 else 2
    nlive,rel,relH,fullH,lowH,ex=main(0,1<<hi,CF)
    print("live total",nlive,"| in counted range: relay",rel,"relay within horizon",relH,"full within horizon",fullH,"lower arm pays in horizon",lowH)
    for e in ex: print(e)
