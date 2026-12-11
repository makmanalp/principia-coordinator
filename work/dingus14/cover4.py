import sys
from fractions import Fraction as Fr
sys.path.insert(0,'<repo>/work/dingus14')
import cover as c
exec(open('<repo>/work/dingus14/cover2.py').read().split('cat=dict')[0])
from rows import v23
for i in (7,22,25,42,34,21):
    r=ROWS[i]; kind=cls(r['b'],r['bs'])
    fB=c.classes(r['b'],r['bs'],c.FOOT)
    if kind=='H2': fB=c.reduce_(fB|c.image_classes(r['b'],r['bs'],c.FOOT))
    fD=c.classes(r['d'],r['ds'],c.FOOT); fE=c.classes(r['e'],r['es'],c.FOOT)
    rows=[]
    for k in fB:
        d=D(full_cyl([{k},fD,fE]))*k[0]*k[2]; dd=D(full_cyl([{k},fD]))*k[0]*k[2]
        rows.append((float(d),float(dd),k))
    rows.sort(reverse=True)
    full=[x for x in rows if x[0]==1]; fullD=[x for x in rows if x[1]==1]
    print('row',i,kind,'caller classes',len(fB),'fully D&E-qualified:',len(full),'fully D-qualified:',len(fullD),'top cond. densities',[('%.3g'%x[0],'%.3g'%x[1],'2^%d*3^%d'%v23(x[2][0]*x[2][2])) for x in rows[:4]])
    for x in full[:3]:
        k=x[2]; M=k[0]*k[2]; rr=(k[1]*k[2]*pow(k[2],-1,k[0])+k[3]*k[0]*pow(k[0],-1,k[2]))%M if M>1 else 0
        print('   full caller class t=%d mod %d -> B=%d mod %d'%(rr,M,r['b']+r['bs']*rr,r['bs']*M))
# Kelvin's chart: gate <398028178, 859963392>, row 7 part t=66 mod 729
r=ROWS[7]; fD=c.classes(r['d'],r['ds'],c.FOOT); fE=c.classes(r['e'],r['es'],c.FOOT)
k=(1,0,729,66)
print('chart 398028178 mod 2^17*3^8, row-7 part: D&E cond density %.4g, D only %.4g'%(D(full_cyl([{k},fD,fE]))*729,D(full_cyl([{k},fD]))*729))
