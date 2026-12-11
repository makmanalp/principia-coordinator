import sys; sys.path.insert(0,"<scratch>/d10s")
from lib import *
L=load_lists()
print(len(L),'lists')
from collections import Counter
print(Counter((k[0],t) for k,(fn,t,f) in L.items()).most_common(60))
json.dump({k[0]+'|'+k[1]:[fn,t,f] for k,(fn,t,f) in L.items()},open('lists.json','w'))
