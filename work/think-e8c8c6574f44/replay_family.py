# even H>=10: word W_H = PRE + 'ohh'*((H-10)//2) + 'r' joins 1+f/8 to 3^(H/2-1) w with one Low gate
import random, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from replay_even import run
PRE="drddddddddrdddddrdgohhohohhohhhhohhhhhhhhhohhhh"
rng=random.Random(11); tot=0
for H in list(range(4,62,2))+[100,256,1000]:
    W=PRE+'ohh'*((H-10)//2)+'r' if H>=10 else None
    if W is None: continue
    w0=(17*pow(2,-H,243))%243
    if w0%2==0: w0+=243
    ws=[w0,w0+486]+[w0+486*rng.getrandbits(b) for b in (5,20,64,300) for _ in range(10)]
    bad=[w for w in ws if run(1+((w<<H)>>3),W)!=(3**(H//2-1)*w,1)]
    tot+=len(ws)
    if bad: print('H',H,'FAIL',len(bad),run(1+((bad[0]<<H)>>3),W) if bad[0]<10**6 else '')
print('tested',tot,'parents, even H 10..60,100,256,1000')
# where is the gate: print gate parent c for H=10 least cofactor, as affine data
