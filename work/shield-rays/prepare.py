from pathlib import Path
from math import gcd
import lzma,json, re, sys, zlib, base64, hashlib, subprocess
R=Path(sys.argv[1])
def read(n):return (R/('Row314'+n+'.lean')).read_text()
def parse(glob,kind,pat):
 books={}
 for path in sorted(R.glob('Row314'+glob+'.lean')):
  for k,rhs in re.findall(r'def (\w+) : List '+kind+r' := \[([^\n]+)',path.read_text()):
   assert k not in books
   books[k]=[tuple(map(int,v)) for v in re.findall(pat,rhs)]
 return books
def sub(f,r,p):a,s=f;return a+s*r,s*p
def index(f,g):
 a,s=f;x,y=g
 assert a>=x and (a-x)%y==0 and s%y==0,(f,g)
 return (a-x)//y,s//y
def residues(f,g):
 a,s=f;x,y=g
 assert (a-x)%y==0 and s%y==0,(f,g)
def checker():
 gate=r'⟨⟨(\d+),(\d+)⟩,\d+,(?:true|false)⟩'
 foot=parse('FootData[0-9]*','Gate',gate)
 companion=set(re.findall(r': CompanionBook (\w+)',read('FootData')))
 cheap=parse('JointCheapData[0-9]*','Gate',gate)
 paired={(k,b):(int(a),int(s)) for k,a,s,b in re.findall(r'\| (of\w+) : Paired ⟨(\d+),(\d+)⟩ (\w+)',read('FootCallerCheapCatalog'))}
 direct={int(i):(int(a),int(s)) for i,a,s in re.findall(r'\| gate(\d+) \(t : ℕ\) : Donors \((\d+)\+(\d+)\*t\)',read('DirectSupport'))}
 inside=parse('InteriorBooks*','Receipt','⟨'+gate+',')
 valid=set(re.findall(r'(?:Path) : PathData (b\w+)',read('JointInteriorCore')))
 interior={(a%s,s) for k in valid for a,s in inside[k]}
 images={int(i):(int(a),int(s)) for i,a,s in re.findall(r'\| ray(\d+) \(t : ℕ\) : DirectImages \((\d+)\+(\d+)\*t\)',read('RepriceLower'))}
 six={b:(int(a),int(s)) for a,s,b in re.findall(r': Book ⟨(\d+),(\d+)⟩ Row314FootRank\.(\w+)',read('CarrySixCatalog'))}
 assert 'ray11 (t : ℕ) (six : (7422300082+5804752896*t)%4608=946) : SixImages (7422300082+5804752896*t)' in read('TwoFamilyLower')
 assert 'breplace243_158 : Used replace243_158' in read('TwoFamilyIndependentOneBooks')
 ticket=parse('IndependentOwnOneData002','Ticket','⟨'+gate+',')['replace243_158'][7]
 def footmatch(f,w):
  k,i=w
  assert k in companion and 0<=i<len(foot[k])
  residues(f,foot[k][i])
 def legacy(f,b,i,targ):
  assert b in companion and [x for x,y in foot[b]]!=[x for x,y in foot['b81_28']]
  assert 0<=i<len(foot[b])
  u,p=index(f,foot[b][i]);src=sub(six[b],u,p)
  residues(src,(946,4608));index(src,targ)

 def check(f,tag,*args):
  a,s=f
  assert a>0 and a%9==1 and s%9==0
  if tag in ('D','S','C'):
   assert a<B[0] and s<=B[1]
   residues(f,(82,576))
   if tag=='D':index(f,images[args[0]])
   if tag=='C':legacy(f,'b81_73',0,ticket)
   if tag=='S':legacy(f,'b6561_3297',args[0],(7422300082,5804752896))
   return
  assert a<2**30*B[0] and s<=2**30*B[1]
  residues(f,(2098,2304))
  for h,p in [(1522,2304),(370,4608),(2674,9216),(6010930,9437184)]:
   assert (a-h)%gcd(s,p)!=0
  if tag=='I':
   k,i=args
   assert k in valid and 0<=i<len(inside[k])
   residues(f,inside[k][i])
  elif tag=='R':index(f,direct[args[0]])
  elif tag=='P':
   b,i,k,j=args
   assert 0<=i<len(cheap[b])
   u,m=index(f,cheap[b][i])
   footmatch(sub(paired['of'+b[4:],b],u,m),(k,j))
  elif tag=='F':
   u,m=index(f,(82+288*127,288*288))
   footmatch(sub((82+288*226,288*512),u,m),args)
  else:raise ValueError(tag)
 return check
def upper(f):a,s=f;return 9*a-1,9*s
def sub(f,r,p):a,s=f;return a+s*r,s*p
def T(f):
 a,s=f
 assert a>0 and s>0
 while s%2==0:
  if a%2:a,s=3*a+1,3*s
  a//=2;s//=2
 return a,s
if not __debug__:raise RuntimeError('run with assertions enabled')
buf=Path(sys.argv[2]).read_bytes()
if sys.argv[2].endswith('.b64'):buf=lzma.decompress(base64.b64decode(buf))
t,m,cols=json.loads(buf)
book=[[i,j,d,*tag] for i,j,d,tag in zip(*cols,strict=True)]
assert (t,m)==(0,1)
assert 0<=t<m and m&(m-1)==0
B=27023769890578+21134460321792*t,21134460321792*m
assert (B[0]%18345885696,B[1]%18345885696)==(280260370,0)
assert (B[0]%576,B[1]%576)==(82,0)
check=checker();helpers=[]
for i,j,d,tag,*args in book:
 assert i>=0 and j>=0 and tag in ('I','R','P','F')
 s=2**i*3**j
 f=d+s*B[0]//B[1],s
 assert f[0]%2304==2098 and s%9437184==0 and f[0]%9437184!=6010930
 check(f,tag,*args);helpers.append(f)
assert len(set(helpers))==len(helpers)

import math
roots=[T(B),T(upper(B))]
links=[(T(h),T(upper(h))) for h in helpers]
groups={}
for x,y in links:groups.setdefault(x,[]).append(y);groups.setdefault(y,[]).append(x)
ids={};c=0
for x in roots+list(groups):
 if x in ids:continue
 ids[x]=c;queue=[x]
 for y in queue:
  for z in groups[y]:
   if z not in ids:ids[z]=c;queue.append(z)
 c+=1
assert ids[roots[0]]==0 and ids[roots[1]]==1
print(len(ids),c)
for (a,s),i in ids.items():
 k=round(math.log(s,3));assert 3**k==s
 print(a,k,i)
