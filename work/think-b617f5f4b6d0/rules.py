import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from descent import descend
G=int(sys.argv[1]); M=int(sys.argv[2]); cap=int(sys.argv[3])
bad=0
for r in range(M):
    res=descend(M,r,G,True,cap,12)
    if res is None: bad+=1; print("z =",r,"mod",M,"NONE")
    elif len(sys.argv)>4: print("z =",r,"mod",M,res)
print("G",G,"mod",M,"uncovered",bad)
