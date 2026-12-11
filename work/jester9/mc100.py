import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from common import *
import random
from centre import shield3,share
random.seed(5); NS=150; acc=0.0; nz=0; accr=0.0
for n in range(NS):
    hs=100+288*random.getrandbits(200)
    c3=shield3(hs); sv=float(share(c3)) if c3 else 0.0
    acc+=sv; nz+=sv>0
print('h=100 mod 288 (b=28882 mod 82944): mean Shield share %.5g over %d random 2-adic points; points with share>0: %d'%(acc/NS,NS,nz))
