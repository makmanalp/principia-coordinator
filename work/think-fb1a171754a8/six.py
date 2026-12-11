import json,math
hd=json.load(open('hosted_donors.json'))
B=19051242651603663922; BS=504857282956046106624
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def It(n,k):
    for _ in range(k): n=T(n)
    return n
rows=[(5554,17,59,19,2160772247680609877397298,50992944865584312697749504,'E',17731378,113246208),
(212651,18,59,21,36769282507581608427653170,45327062102741611286888448,'I',161613874,301989888),
(22447137,25,59,21,3881312463906121791593253682,5801863949150926244721721344,'I',16391605042,38654705664),
(43215905,26,58,20,7472419782530361479564626738,11603727898301852489443442688,'I',19517672242,77309411328),
(61006217,26,59,21,10548525193492082213880373042,11603727898301852489443442688,'I',64611458866,77309411328),
(256641119,28,58,20,44375564349138479062301528626,46414911593207409957773770752,'E',109926666802,309237645312)]
inter={}
for S,C in hd['InteriorDonors']: inter.setdefault(S,set()).add(C)
fams={k:hd[k] for k in ('Called','DirectSupport','VirtualLocal')}
for t0,p,k,a,H,Hs,tag,C,S in rows:
    ok=True
    for v in (0,1,2,7,10**30+3):
        t=t0+(v<<p); b=B+BS*t; h=H+Hs*v
        ok&= 0<h<b and h%2304==2098 and h%9==1 and h%S==C and h%9437184!=6010930
        ok&= It(b,k)==It(9*h-1,a) and It(9*b-1,k)==It(h,a)
    ini=any(S%S0==0 and C%S0 in cs for S0,cs in inter.items())
    # hosted sub-gates hit by the E class: fraction of v
    hits=[]
    if tag=='E':
        for nm,xs in fams.items():
            for S2,C2 in xs:
                if S2%S: continue
                if C2%S!=C: continue
                g=math.gcd(Hs,S2)
                if (C2-H)%g: continue
                hits.append((nm,S2//g))
    print(t0,p,'replay',ok,'tag',tag,'gate in hosted Interior list:',ini,'| hosted sub-gates met:',len(hits),'v-density sum',sum(1/x for _,x in hits),sorted(set(hits))[:4], 'Hs 2-adic',(Hs&-Hs).bit_length()-1,'9437184|Hs',Hs%9437184==0,'55H<B',55*H<B+BS*t0, 'Hs<=BS*2^p',Hs<=BS<<p)
