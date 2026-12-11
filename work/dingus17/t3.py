import sys; sys.path.insert(0,'<repo>/work/dingus17')
from graph import *
from collections import Counter
only6=[l for l in II if all(kind(g[0])=='h6' for g in l['gates'])]
print('II leaves with only h6 gates',len(only6))
for l in only6: print(l['book'],l['const'],l['slope'],l['gates'])
print('h6 gate-free leaves',[(l['const'],l['slope']) for l in I6 if not l['gates']])
# overlapping alternatives per book
