import sys
sys.path.insert(0,'<repo>/work/dunce7'); sys.path.insert(0,'<repo>/work/dunce8')
import io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import exch
from exch import *
for nm,(c0,cs) in {'E22':(282412824274,990677827584),'D34':(9451038347794,20061226008576),'E34':(340237380520594,722204136308736)}.items():
    print(nm,'checked',fl(dens(checked(c0,cs))),'shield',fl(dens(shield(c0,cs,2))),'h%2',((c0-82)//288)%2)
five={'row22 gate4':(61001170043698,213986410758144),'row34 gate2':(21775192353326386,46221064723759104),'row34 gate3':(87100769413306162,184884258895036416),'row34 gate4':(10582743483717488434,22463437455746924544),'row34 gate7':(33603691903282,71328803586048),'B34':(755230299236146,1603087953297408),'B22':(528926807602,1855425871872)}
for nm,(c0,cs) in five.items():
    h0=(c0-82)//288; hs=cs//288
    print(nm,'Foot dens',fl(dens(foot(c0,cs))),'h%%288=%d (127?) hs%%288=%d'%(h0%288,hs%288),'h%1728',h0%1728,'Raised? c%9437184=',c0%9437184)
