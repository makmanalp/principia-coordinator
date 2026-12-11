#!/usr/bin/env python3
"""Parse the certificate lists of Ledger/DirectedFourAddressGatesDeep.lean -> covered classes of k mod 3^8.
usage: classes.py <DirectedFourAddressGatesDeep.lean>   (prints counts; writes covered.txt: 6561 chars 0/1)"""
import re,sys
src=open(sys.argv[1]).read()
cov=[0]*6561; ncert=0; depth={}
for m,body in re.findall(r'def m(\d+)_\d+ : List \(ℕ × ℕ × ℕ\) := \[(.*?)\]',src,re.S):
    m=int(m)
    for k0,A,a in re.findall(r'\((\d+),(\d+),(\d+)\)',body):
        ncert+=1; k0=int(k0); depth[m]=depth.get(m,0)+1
        for k in range(k0,6561,m): cov[k]=1
print("certs",ncert,"covered",sum(cov),"of 6561; by modulus",depth)
# rho_j: density of classes mod 3^j fully covered
for j in range(1,9):
    M=3**j; full=sum(all(cov[k] for k in range(r,6561,M)) for r in range(M)); print("j",j,"fully covered classes",full,"/",M,"= %.4f"%(full/M))
open("covered.txt","w").write("".join(map(str,cov)))
