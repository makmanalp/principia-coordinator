# E2: the landed Mersenne family in S (TriplingMersenneSupport.in_sparse): B_e=(2^(e+5)-34)/3, e=253+4374k. Pair (B, 9B-1).
import sys; sys.path.insert(0,'.')
from e1 import T
def orbit_idx(x):
    d={}; i=0
    while x!=1: d[x]=i; x=T(x); i+=1
    d[1]=i; return d
for k in range(3):
    e=253+4374*k; B=((1<<(e+5))-34)//3; assert 3*B==(1<<(e+5))-34
    bb=bin(B)[2:]; r=(len(bb)-9)//2
    assert bb=='1'+'01'*r+'01001010', bb[-12:]
    nb=bin(9*B-1)[2:]; assert nb=='10'+'1'*(e+5-7)+'0011001'
    d=orbit_idx(B); y=9*B-1; j=0
    while y not in d: y=T(y); j+=1
    print("e=%d size(B)=%d: arms merge at a value of %d bits after %d steps (B) / %d steps (9B-1); steps of B to 1: %d"%(e,B.bit_length(),y.bit_length(),d[y],j,d[1]))
