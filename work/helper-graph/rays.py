"""Parse the landed ray certificates for row 224 heights 19 and 21
(ThreeSaturated224Nineteen ng0..7, ThreeSaturated224TwentyOne gates0..7) and classify every
helper ray a+b*m against its caller A+B*m: row, height, exact sup of helper/caller ratio.
usage: python3 -I rays.py <dir with fetched lean files>"""
import re,sys
from fractions import Fraction as F
D=sys.argv[1]; P='Collatz_Community_Ledger_'
def v2(x):
    n=0
    while x%2==0: x//=2; n+=1
    return n
def cls(b):
    if b%288==244: return (224,v2(56+72*(b//288)),(b//288)%12==9)
    if b%144==91: return (303,v2(3*b-1),(b//144)%8==5)
    if b%288==82: return (314,v2(46+162*(b//288)),(b//288)%4==3)
    return ('nb',0,False)
def raycls(a,b):
    # class of a+b*m for all m: sample m=0..63, report set
    return sorted({cls(a+b*m)[:2] for m in range(64)})
out=[]
for fn,gp in [('ThreeSaturated224Nineteen',r'ng(\d)'),('ThreeSaturated224TwentyOne',r'gates(\d)')]:
    s=open(f'{D}/{P}{fn}.lean').read()
    for m in re.finditer(r'def '+gp+r'\s*:\s*List Ray\s*:=\s*\[([^\]]*)\]',s):
        idx=m.group(1); rays=[tuple(map(int,x)) for x in re.findall(r'\((\d+),(\d+)\)',m.group(2))]
        fm=re.search(r'follows\s+'+gp.replace(r'(\d)',idx)+r'\s+\((\d+),(\d+)\)',s)
        A,B=int(fm.group(1)),int(fm.group(2))
        for a,b in rays:
            # sup over m>=0 of (a+b m)/(A+B m)
            sup=max(F(a,A),F(b,B)); out.append((fn[-8:],idx,cls(A)[:2],raycls(a,b),float(sup),float(F(b,B))))
import collections
print('certificates',len({(o[0],o[1]) for o in out}),'rays',len(out))
agg=collections.defaultdict(list)
for o in out: agg[(o[2],tuple(o[3]))].append(o[4])
for k,v in sorted(agg.items(),key=lambda t:str(t)): print(k[0],'->',k[1],'n=',len(v),'max ratio %.3f min %.3f'%(max(v),min(v)))
