import sys, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "shell-ladder-all-heights"))
from fractions import Fraction as F
import symb
CM=int(sys.argv[1]); VB=int(sys.argv[2]); PM=int(sys.argv[3])
A=200
seen={}
for p in range(4,PM):
    for j in range(-2,22):
        for base,mod in ((244,288),(82,288),(91,144)):
            c = base - mod*((CM+base)//mod)
            while c<=CM:
                lo=symb.classify(A,p,A//2+1-j,F(c),VB)
                if lo: 
                    up=symb.classify(A,p,A//2+1-j+2,9*F(c)-1,VB)
                    if up:
                        for z in (lo,up):
                            if z[0][0]=='M' and z[3]-z[4]>=1:
                                print(p,j,c,'lo',lo[0][0],lo[3],lo[4],'up',up[0][0],up[3],up[4])
                                break
                c+=mod
