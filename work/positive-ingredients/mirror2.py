# Mirror of families B, C: sources 2^j+1 with -(2^j+1) in the row; mirrored comparison says basin(2^j+1)=1 under 3x-1.
CYC={1:1,2:1,5:5,7:5,10:5}
for x in [17,25,37,55,82,41,61,91,136,68,34]: CYC[x]=17
def basin(m):
    x=m
    while x not in CYC: x=(3*x-1)>>1 if x&1 else x>>1
    return CYC[x]
for name,(r,h),par in (('B',(6783,10368),lambda j:(2**(j+7)+38)//9),('C',(85503,124416),lambda j:(2**(j+15)+578)//27)):
    js=[j for j in range(12,3000) if (-(2**j+1)-4*r-3)%(4*h)==0]
    out=[]
    for j in js:
        c=par(j); assert c%144==134
        bc,bg=basin(c),basin(9*c+1); assert {bc,bg}=={basin(2**j+1),1} or bc==bg==1
        out.append((j,bc,bg))
    print(name,'mirror j class: first',js[:3],'step',js[1]-js[0],'members',len(js),'failing',[o for o in out if o[1]!=o[2]][:8],'count',sum(o[1]!=o[2] for o in out))
