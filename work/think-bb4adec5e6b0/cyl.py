import random,sys
exec(open('xcheck.py').read().split('random.seed(1)')[0])
random.seed(9); ell=int(sys.argv[1]); L=int(sys.argv[2]); bad=[]; worst=0; maxL=0
for c in range(1<<(ell-3)):
    pre=[1,1,0]+[(c>>i)&1 for i in range(ell-3)]
    ok=False
    for tr in range(400):
        bits=pre+[random.getrandbits(1) for _ in range(L-ell)]
        ts=[t for t in (chain(bits,k) for k in [7]+list(range(8,31,2))) if t]
        if ts: ok=True; worst=max(worst,tr+1); maxL=max(maxL,min(ts)); break
    if not ok: bad.append(''.join('H' if b else 'O' for b in pre))
print('ell',ell,'cylinders',1<<(ell-3),'without served extension found:',bad,'max tries',worst,'max serving length used',maxL)
