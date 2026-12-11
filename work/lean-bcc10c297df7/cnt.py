import sys
sys.path.insert(0,'<repo>/work/audit-R3')
from decode import load
rays=load('<repo>/work/lean-bcc10c297df7/TMS.lean')
L=196609*21794*2
tot=0
for (n0,s,p0,P) in rays:
    if P>0 and p0<L: tot+=(L-p0)//P+1
print(len(rays),tot)
