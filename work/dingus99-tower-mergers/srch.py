import sys
J=int(sys.argv[1]); SM=int(sys.argv[2])
# B[i] = set of beta for words of length L with i odd steps
def decode(beta,j,i):
    w=['0']*j
    for l in range(i):
        p=(beta & -beta).bit_length()-1
        w[p]='1'
        beta-=3**(i-1-l)*2**p
    assert beta==0
    return ''.join(w)
B=[{0}]
for L in range(1,J+1):
    nb=[set() for _ in range(L+1)]
    for i,S in enumerate(B):
        nb[i]|=S                      # letter 0
        nb[i+1]|={3*b+2**(L-1) for b in S}   # letter 1
    B=nb
    j=L
    for s in range(1,SM+1):
        for i in range(s,j+1):
            ip=i-s
            A={b+3**i for b in B[i] if b%2==0}
            C={b-3**ip for b in B[ip]}
            for v in sorted(A&C):
                V=decode(v-3**i,j,i); Vp=decode(v+3**ip,j,ip)
                print(f"s={s} j={j} i={i} i'={ip}  V={V}  V'={Vp}")
