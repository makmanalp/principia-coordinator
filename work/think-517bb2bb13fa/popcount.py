import json,sys
sys.path.insert(0,'<repo>/work/think-517bb2bb13fa')
from dy import *
raw=json.load(open(sys.argv[1]))
t=Trie()
for r,mm,s in raw: add(t,r,mm.bit_length()-1)
norm(t)
cl=classes(t)
print('population count mod 2^29:',count(t,0,29),'classes',len(cl))
json.dump(cl,open(sys.argv[2],'w'))
from collections import Counter
print(sorted(Counter(k for r,k in cl).items()))
print(Counter(s[0] for r,mm,s in raw))
