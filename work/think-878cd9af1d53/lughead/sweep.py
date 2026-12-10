import nbhd_lib as L
mx=0;cnt=0;g0=0
for k in range(0,400):
    B=10+144*k
    W,g=L.word(B); N=L.need_bits(W)
    end,gates=L.run((B,2**N),W)
    assert end==(9*B-1,9*2**N) and gates==2*abs(g)
    cnt+=1; mx=max(mx,N); g0+= (g==0)
print('all k<400 verified on full rays B+2^N t; max N',mx,'; gate-free (g=0):',g0)
# fee rays for B=442
W,g=L.word(442);N=L.need_bits(W)
a,b=442,2**N;fe=set()
for c in W:
    if c=='G': fe.add((a%(2**12*3**6)))
    (a,b),_=L.run((a,b),c)
    if c=='R': fe.add((a%(2**12*3**6)))
print('fees of W_442 modulo 2^12*3^6:',sorted(fe))
