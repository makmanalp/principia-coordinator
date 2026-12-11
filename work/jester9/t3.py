import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from common import *
import model as _m
import collections
allg=[]
for d in (FOOTL,WIDEL,INTL,_m.TICK):
    for n,l in d.items(): allg+=[(g[0],g[1]) for g in l]
allg+=DIRECT+SIXIM+[(c,s) for (n,c,s,ns,l) in BOOK]+[(c,s) for (n,c,s,l) in REG]
print(len(allg),'max const bits',max(c for c,s in allg).bit_length(),'max slope bits',max(s for c,s in allg).bit_length(),'max v2 slope',max(v(s,2) for c,s in allg),'max v3',max(v(s,3) for c,s in allg), 'non-2-3 slopes',sum(1 for c,s in allg if s!=2**v(s,2)*3**v(s,3)))
print('BOOK',len(BOOK),'book gates',sum(len(booklist(ns,l)) for (n,c,s,ns,l) in BOOK),'USED tickets',sum(len(_m.TICK[n]) for n in USED))
print('book slopes v2,v3',collections.Counter((v(s,2),v(s,3)) for (n,c,s,ns,l) in BOOK).most_common(8))
