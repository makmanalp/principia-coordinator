import sys; sys.path.insert(0,'.')
exec(open('tab.py').read().split("R={")[0])
N=120000
bot=[b for b in range(1,N) if row(b)]
import bisect
def sets(f,M,b,orig=False):
    return {c for c in bot if (c<b if orig else f(c)*c<f(b)*b)}
bad=0;cnt=[0,0,0]
import random
random.seed(1)
for b in random.sample(bot,400):
    U=sets(WU,0,b)
    if WU(b)==res(b):
        cnt[0]+=1
        if not U<=sets(res,0,b): bad+=1
    if WU(b)==81:
        cnt[1]+=1
        if not U<=sets(None,0,b,True): bad+=1
    if row(b)==303 and v2(3*b-1)>=8 and WU(b)==122:
        cnt[2]+=1
        if not U<=sets(W303,0,b): bad+=1
        if not U<=sets(W19,0,b): bad+=1
print('checked',cnt,'violations',bad)
# strictness examples: 224 low caller b: helpers lost from orig to WU
b=244+288*5; print(b, v2(m224(b)), len(sets(None,0,b,True)), len(sets(res,0,b)), len(sets(WU,0,b)))
b=91+144*13; print(b, v2(3*b-1), 'orig',len(sets(None,0,b,True)),'W303',len(sets(W303,0,b)),'WU',len(sets(WU,0,b)))
