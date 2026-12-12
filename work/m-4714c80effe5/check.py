# Exact-integer replay for the ray-40 vacuity audit (m-4714c80effe5). stdlib only; run: python3 -I check.py
def T(n): return n//2 if n%2==0 else (3*n+1)//2
def it(n,k):
    for _ in range(k): n=T(n)
    return n
b=lambda t:27023769890578+21134460321792*t      # Row314Ray40Expanded.caller = RayFortyPaidDoors.b
c=lambda t:17833634335+13947137604*t            # Row314Ray40SmallOdd.helper
x=lambda t:40125677255+31381059609*t            # RayFortyPaidDoors.x
ok=True
def chk(name,cond):
    global ok; ok&=bool(cond); print(name, bool(cond))
ts=list(range(0,400))+[2842015265+2**32*u for u in range(3)]+[21867814926590260769+2**65*u for u in range(3)]+[2066241023243409176+2**61*u for u in range(3)]
chk("b%576=82, c>0, c%9=1, c%4=3, 1515c<b", all(b(t)%576==82 and c(t)%9==1 and c(t)%4==3 and 1515*c(t)<b(t) for t in ts))
chk("T^30 b = T^2 c = x  (Meets b c)", all(it(b(t),30)==it(c(t),2)==x(t) for t in ts))
chk("T^30 (9b-1) = T^2 (9c-1) = 3x-4  (Meets 9b-1, 9c-1)", all(it(9*b(t)-1,30)==it(9*c(t)-1,2)==3*x(t)-4 for t in ts))
chk("pay32 class = {x = 0 mod 2^32}", all(x(2842015265+2**32*u)%2**32==0 for u in range(5)) and 2842015265<2**32)
chk("pay65 class = {x = 0 mod 2^65}", all(x(21867814926590260769+2**65*u)%2**65==0 for u in range(5)) and 21867814926590260769<2**65)
chk("paid(61) class = {x = 31 mod 2^61}", all(x(2066241023243409176+2**61*u)%2**61==31 for u in range(5)) and 2066241023243409176<2**61)
# pay32: arms meet after the four doors; replay the final 32-step merge of the two door outputs
for u in range(3):
    t=2842015265+2**32*u
    chk("pay32 merge u=%d"%u, it(3250179857405+2541865828329*t,32)==it(7108143348447214+5559060566555523*t,32))
    t=21867814926590260769+2**65*u
    chk("pay65 merge u=%d"%u, it(5181836501194417802+4052555153018976267*t,65)==it(263264568459083+205891132094649*t,65))
    t=2066241023243409176+2**61*u
    chk("paid61 merge u=%d"%u, it(x(t),61)==it(87754856156201+68630377364883*t,61))
# interval chart t=1+8v: buyer v = b(1+8v), T^33 buyer = terminal
buyer=lambda v:48158230212370+169075682574336*v
term=lambda v:8938342108+31381059609*v
chk("buyer v = b(1+8v), T^33 buyer = terminal, T^33(9 buyer-1)=9 terminal-1", all(buyer(v)==b(1+8*v) and it(buyer(v),33)==term(v) and it(9*buyer(v)-1,33)==9*term(v)-1 for v in range(200)))
# interval cylinders: terminal = 1 mod 2^8488 and 2^19772; endpoints and the two inequalities
A=2**1119*(2102928824402888884224*2**34+1)**2*(324518553658426726783156020576256*221464253713733114084818657377881155357234379651943905422706614710235088513393768792064)*(24583*2308*3073*3641**2)
chk("old_pay inequality A*196609*(3^4245+2) <= 2^30*5387*4^4244", A*196609*(3**4245+2)<=2**30*5387*4**4244)
chk("legacy inequality 2^4096*196609*(3^9887+2) <= 5387*4^9886", 2**4096*196609*(3**9887+2)<=5387*4**9886)
for k,name in ((4244,"2^8488"),(9886,"2^19772")):
    m=4**k; v0=((1-8938342108)*pow(31381059609,-1,m))%m
    for v in (v0,v0+m):
        w=(term(v)-1)//m
        lo=it(buyer(v),33+2*k); hi=it(9*buyer(v)-1,33+2*k)
        chk("cylinder %s: endpoints 1+3^k w, 2+3^(k+1) w"%name, term(v)%m==1 and lo==1+3**k*w and hi==2+3**(k+1)*w)
        if k==9886: chk("  Inside(buyer,buyer): 2^4096*196609*max <= buyer", 2**4096*196609*max(lo,hi)<=buyer(v))
        else: chk("  not Inside at budget buyer for this v (old-wallet interval only)", not (2**4096*196609*max(lo,hi)<=buyer(v)))
print("ALL OK" if ok else "FAILED")
