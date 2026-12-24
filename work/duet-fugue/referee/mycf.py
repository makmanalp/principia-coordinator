"""Duet Fugue: certified CF of log2(3) by interval arithmetic (stdlib, fixed point).
ln2 = 2 atanh(1/3), ln3 = 2 atanh(1/2) (series differ from cfcheck.py)."""
import sys, time
P = int(sys.argv[1])          # bits
ONE = 1 << P
def atanh_inv(m):
    # sum_{j>=0} 1/((2j+1) m^(2j+1)), each term floored: true value in [s, s + nterms + tail]
    s = 0; pw = ONE // m; j = 0; m2 = m*m; n = 0
    while pw:
        s += pw // (2*j+1); n += 1
        pw //= m2; j += 1
    # floor errors: each pw floor <=1 ulp accum geometric, each division <=1 ulp; tail < 1 ulp
    return s, s + 3*n + 4
t=time.time()
a2l,a2h = atanh_inv(3); a3l,a3h = atanh_inv(2)
l2l,l2h = 2*a2l, 2*a2h; l3l,l3h = 2*a3l, 2*a3h
# beta in [l3l/l2h, l3h/l2l]
lo=(l3l,l2h); hi=(l3h,l2l)
def cf(num,den,limit):
    out=[]
    while den and len(out)<limit:
        q,r=divmod(num,den); out.append(q); num,den=den,r
    return out
A=cf(*lo, 10**6); B=cf(*hi, 10**6)
m=0
while m<min(len(A),len(B)) and A[m]==B[m]: m+=1
cert=A[:m-1]   # drop last agreeing term for safety
print("bits",P,"certified terms",len(cert),"time %.1fs"%(time.time()-t), file=sys.stderr)
print(" ".join(map(str,cert)))
