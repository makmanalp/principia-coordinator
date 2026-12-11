import sys
MM=int(sys.argv[1])
done=set(); cells=[]
for m in range(6,MM+1):
    d=m-5; P=1<<d
    for h in range(P):
        if any((h%(1<<dd),dd) in done for dd in range(1,d)): continue
        B=82+288*h; x,y=B,9*B-1; o1=o2=0
        for _ in range(m):
            if x&1: x=(3*x+1)//2; o1+=1
            else: x//=2
            if y&1: y=(3*y+1)//2; o2+=1
            else: y//=2
        if x==y and o1==o2+2:
            done.add((h,d)); cells.append((h,d))
print(len(cells))
from collections import Counter
print(sorted(Counter(d for h,d in cells).items()))
print(cells[:5])
import json; json.dump(cells,open('cells%d.json'%MM,'w'))
