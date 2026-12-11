from fractions import Fraction as Fr
blocks={'s':(15,4,5462,16471,'EOEEEOEEEEOOEEE','OEOOEEEEEEEEEEO'),
'e':(22,14,4947833,45119162,'OOOOOOOOOOEOOOEEEOEEEE','EOOEOOEOOEEOEOOEOOOEOO'),
'd':(19,8,118982,553111,'EOEEOOOOEOEEEEOOEEE','OEOOOEEEEEEEOOEOEEO')}
def wordq(w):
    a,q,m=1,0,0
    mins=Fr(1)
    for c in w:
        if c=='O': a*=3; q=3*q+2**m
        m+=1
        mins=min(mins,Fr(a,2**m))
    return a,q,m,mins
for k,(m,o,q,qq,lw,uw) in blocks.items():
    a,ql,ml,mn=wordq(lw); a2,qu,mu,mn2=wordq(uw)
    print(k,a==3**o,ql==q,ml==m,a2==3**o,qu==qq,qq==9*q+3**o-2**m,'minslope',mn,mn2)
sig=Fr(81,32768);lam=Fr(4782969,4194304);mu_=Fr(6561,524288)
for v in range(1,4):
    u=0
    while sig*lam**u*mu_**v<64: u+=1
    print(v,u,15+22*u+19*v,4+14*u+8*v,float(sig*lam**u*mu_**v))
