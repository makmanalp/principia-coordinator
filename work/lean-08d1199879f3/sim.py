import sys
W="ohohohohohohohoddddrddddddrdddddddrdrdddrdrddrdrddrGhohhhhhhhohohhhhohohhohoddddrddddrdgohhohohhhhhhhohhohhhhhohhrddrdrddrdrddrdrddrdrddrGho"
print(len(W), W.count('g')+W.count('G'))
r0=next(r for r in range(243) if 128*r%243==17)
a,b=6*31104,6*128*r0-1
steps=[]
for ch in W+"h"*7:
    if ch=='h':
        assert a%2==0 and b%2==0; na,nb=a//2,b//2
    elif ch=='d': na,nb=2*a,2*b
    elif ch=='o':
        assert a%2==0 and b%2==1; na,nb=3*a,3*b+1
    elif ch=='r':
        assert a%3==0 and (b-1)%3==0; na,nb=a//3,(b-1)//3; assert na%2==0 and nb%2==1
    elif ch=='g':
        assert a%144==0 and (b-10)%144==0; ja,jb=a//144,(b-10)//144
        assert ja%8==0 and ((17+243*jb)%2==1 or (17+243*jb)%8==4)
        na,nb=9*a,9*b-1
    elif ch=='G':
        assert (b+1)%9==0 and a%9==0; ca,cb=a//9,(b+1)//9
        assert ca%144==0 and (cb-10)%144==0; ja,jb=ca//144,(cb-10)//144
        assert ja%8==0 and ((17+243*jb)%2==1 or (17+243*jb)%8==4)
        na,nb=ca,cb
    assert nb>0
    steps.append((ch,a,b,na,nb)); a,b=na,nb
print(r0, a,b, a==31104, b==128*r0)
import json; json.dump({"r0":r0,"steps":steps},open(sys.argv[1],"w"))
