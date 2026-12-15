import sys, math
sys.path.insert(0,'.')
from climb import cell, ending
L3=math.log2(3)
dev=[];tot=[]
for s in range(5,301):
    for e in (0,1):
        V,Vp,Tt,z=cell(s,e); h=3+2*(s-5)+e
        RQ=Vp[Tt:]; ch=RQ.count('1')*L3-len(RQ)
        dev.append(ch+math.log2(z))
        t=Vp.count('1')*L3-len(Vp); tot.append((t+(s+1)*L3, t/h, h))
print("ending: log2(upper change)+log2(z): min %.2f max %.2f"%(min(dev),max(dev)))
print("whole word: log2(upper change)+log2(3^(s+1)): min %.2f max %.2f"%(min(x[0] for x in tot),max(x[0] for x in tot)))
print("total change / h at h>=100: min %.3f max %.3f"%(min(x[1] for x in tot if x[2]>=100),max(x[1] for x in tot if x[2]>=100)))
# ending law on all z<=200000
d2=[]
for z in range(1,200001):
    RP,RQ=ending(z); d2.append(RQ.count('1')*L3-len(RQ)+math.log2(z))
print("all z<=2e5: ending log2 change + log2 z in [%.2f, %.2f]"%(min(d2),max(d2)))
