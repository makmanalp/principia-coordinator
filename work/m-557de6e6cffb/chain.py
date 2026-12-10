"""Least integer class-multiplier chain from exact gate ratios.  Usage: python3 chain.py bottom,rows cover1.tsv cover2.tsv ... (in order of elimination)"""
import sys,subprocess,re
from fractions import Fraction as F
lam={x:1 for x in sys.argv[1].split(',')}; n=0
for f in sys.argv[2:]:
    out=subprocess.run([sys.executable,'check_rel_low.py',f],capture_output=True,text=True,check=True).stdout
    T=re.search(r'OK target (\d+)',out).group(1); buy={}
    for m in re.finditer(r'^\s+(\w+) \[.*?\] max (\d+)(?:/(\d+))?',out,re.M):
        if m.group(1)!='own': buy[m.group(1)]=F(int(m.group(2)),int(m.group(3) or 1))
        else: assert F(int(m.group(2)),int(m.group(3) or 1))<1
    assert all(Y in lam for Y in buy),(T,buy.keys())
    mx=max(lam[Y]*r for Y,r in buy.items()); lam[T]=mx.numerator//mx.denominator+1
    for Y,r in buy.items(): assert lam[Y]*r<lam[T]; n+=1
    b=max(buy,key=lambda Y:lam[Y]*buy[Y]); print(T,lam[T],'binding',b,buy[b],float(buy[b]))
print('charged',152*max(lam.values()),'; inequalities checked',n)
