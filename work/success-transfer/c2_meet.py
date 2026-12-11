"""Transfer tests 3/4 (exact): do the paid families meet DreamingOfClouds' cylinder
C_2 = {B % 4096 = 1370, B % 3^46 = c2}  (C2LowerArmForced)?
 (a) first_label pulse class  B = center mod 2^81  (27B+2 = 16t, 2^77 | t)   [2-adic]
 (b) InputIndexedPaidReturn   D_j B = A_j mod 3^(52j+64)                      [3-adic]
 (c) ElasticTowerRow275 late members: 3^39 | 32B-5                           [3-adic]"""
c2=4420194274843909107949; M3=3**46
center=2238751517804868842048474
def v3(x):
    v=0
    while x%3==0 and x: x//=3; v+=1
    return v
assert (27*center+2)%2**81==0
print("(a) center % 4096 =",center%4096,"(C_2 needs 1370) ->","MEETS" if center%4096==1370 else "disjoint (2-adic)")
print("    2-adic agreement depth of C_2 residue with -2/27: v2(27*1370+2) =",(lambda x:(x&-x).bit_length()-1)(27*1370+2))
x=32687*c2-5462
print("(b) v3(32687*c2-5462) =",v3(x),"; cylinder j needs D_j*B = A_j mod 3^(52j+64), which forces v3 = 4j+2 (j>=1: >=6) and, at j=0, 32*B = 5 mod 3^46")
print("    j=0 test: (32*c2-5) % 3^46 == 0 ?",(32*c2-5)%M3==0)
A=5; D=32
for j in range(0,14):
    # family j: D_j*B = A_j mod 3^(52j+64)  => B mod 3^46 fixed
    r=A*pow(D,-1,M3)%M3
    hit=(r==c2)
    if hit: print("    j=%d residue equals c2"%j)
    A=81*A+5462*D; D*=32768
print("(c) v3(32*c2-5) =",v3(32*c2-5),"(late tower members need >= 39)")
print("    => C_2 is disjoint from every InputIndexedPaidReturn cylinder (j=0..13 checked directly; j>=1 excluded by v3=2).")
