import sys
from fractions import Fraction
from collections import Counter
cl=Fraction(0); op=Fraction(0); oc=Counter(); n=0; no=0; mp=Counter()
for f in sys.argv[1:]:
    for l in open(f):
        h=l.split('|')[0].split()
        if not h: continue
        if h[0]=='CLOSED': cl+=Fraction(1,int(h[2])); n+=1; mp[int(h[2])]+=1
        elif h[0]=='OPEN': op+=Fraction(1,int(h[2])); no+=1; oc[(int(h[1])%2187, 'cap' if 'cap' in l else '')]+=1
print("closed leaves",n,"share",float(cl),"open cells",no,"share",float(op))
print("open by q mod 2187:",sorted(oc.items()))
print("leaf periods:",sorted(mp.items()))
