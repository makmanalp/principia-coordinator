import sys
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def forced(A,v,p):
    # A + 2^v 3^p s : apply v forced steps -> (A', p') meaning A' + 3^p' s
    for i in range(v):
        if A%2==0: A//=2
        else: A=(3*A+1)//2; p+=1
        v2=v-i-1
    return A,p
def state(A1,v1,p1,A2,v2,p2):
    a,pa=forced(A1,v1,p1); b,pb=forced(A2,v2,p2)
    # arms a+3^pa s, b+3^pb s ; x = smaller exponent arm ; x=a+3^pa s is NOT uniform unless pa=0... 
    # y - 3^k x = const, x ranges over a full residue system 2-adically (3^pa odd) -> fine
    if pa<=pb: return (pb-pa, b-3**(pb-pa)*a, "x=first")
    return (pa-pb, a-3**(pa-pb)*b, "x=second")
hB,hC,D,a_,b_=679,143,10,3,3
print("one-arm upper pair 679:", state(737+2592*hB,D+5,4, 737+2592*hC,a_+5,b_+4))
# direct pair on same cylinder h=679+1024 s : B=82+288h = 82+288*679 + 2^15*9 s ; 9B-1
B0=82+288*hB
print("direct pair on 679 mod 1024:", state(B0,15,2, 9*B0-1,15,4))
print("direct generic:", state(82,5,2,737,5,4))
