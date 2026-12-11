# number of residues mod 2^k surviving the coefficient stopping-time sieve = number of parity words
# of length k with 3^o > 2^j at every prefix (j steps, o odd steps).
import collections
cur={0:1}
for j in range(1,69):
    nxt=collections.Counter()
    for o,c in cur.items():
        for o2 in (o,o+1):
            if 3**o2>2**j: nxt[o2]+=c
    cur=nxt
    if j in (11,16,17,20,22,24,28,32,34,40,46,64,68):
        s=sum(cur.values()); print('k=%d survivors %d density %.6f  x0.535386 = %.6f'%(j,s,s/2**j,s/2**j*0.535386))
