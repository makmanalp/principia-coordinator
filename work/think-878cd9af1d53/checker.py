"""Input-free exact affine-ray verification for the height-25 boundary reduction.
All tuples represent (constant, nonnegative cofactor slope).
This is arithmetic verification, not a Lean kernel certificate.
"""
from hashlib import sha256
import json
W={
 6:'IDDIDDIDDDIDGOHOOHHHHOOHOHOHOOHOHHHOHHHHIIIIIIIII',
 7:'DDDDDDIDGOHOOHOOHHOHOHHOHOOHHOHHHHHHIIIIIIIIIIII',
 14:'ODDDDDDIDDIDGOHOOOOHOOOHOOHOOOOOHHOHHHHOHOHHOOHOHHOOHHHHHOHHHHIIIIIIIIIIIIIIIIIIIIIIIII'}
LOW='HOHHHOOHOOHOHOHOOOOHHHHHOOHOHOHHHOOOHOHHOHHH'
HIGH='OHOOHHOOHHOHOOHOHHHHOOHOHOHOHOHHHOHHOOOHHHHOHHH'
flip=dict(zip('HDOIGR','DHIORG'))
def reverse(s): return ''.join(flip[c] for c in s[::-1])
def v2(n):
 assert n>0
 return (n&-n).bit_length()-1

def run(x,word):
 a,b=x;fees=[]
 for c in word:
  if c=='H': assert a%2==b%2==0; a,b=a//2,b//2
  elif c=='O': assert a%2==1 and b%2==0; a,b=(3*a+1)//2,3*b//2
  elif c=='D': a,b=2*a,2*b
  elif c=='I':
   assert a%3==2 and b%3==0
   a,b=(2*a-1)//3,2*b//3
   assert a%2==1 and b%2==0
  elif c in 'GR':
   if c=='G': C=(a,b);a,b=9*a-1,9*b
   else:
    assert (a+1)%9==b%9==0
    a,b=(a+1)//9,b//9; C=(a,b)
   c0,c1=C
   assert c0%144==10 and c1%144==0
   assert (27*c0+2)%16==27*c1%16==0
   q0,q1=(27*c0+2)//16,27*c1//16;h=v2(q0)
   assert h in (0,2) and q1%2**(h+1)==0
   fees.append((c0,c1,h))
  else: raise AssertionError(c)
  assert a>0 and b>=0
 return (a,b),fees

def phase_word(p):
 if p%3==1:
  t=next(t for t in range(27) if 64*p*pow(2,14*t,81)%81==52)
  return reverse(W[14])*t+reverse(W[6])+W[14]*t+W[7],2*t+2,t
 t=next(t for t in range(27) if 8192*p*pow(2,14*t,81)%81==52)
 return reverse(W[7])+reverse(W[14])*t+reverse(W[6])+W[14]*(t+1),2*t+3,t

def ray(h,m,r):
 b=m*2**h;a=2**h*(r*pow(2**h,-1,m)%m)
 if not a:a=b
 return a,b

def count(fees):
 return {str(h):sum(c[2]==h for c in fees) for h in (0,2)}
LOW_B='HOHHOHO'; LOW_C='HOHHOHHHOHOHHOOOHOHOHHHO'; UP_C='OHOOOOHOHHOOH'
HALF='OH'*24+reverse(HIGH)+'R'+LOW+reverse('OH'*22)
QUARTER='OH'*13+reverse('OHOOHHHOOHHOOHOHHOHHH')+'R'+'HOHHH'+reverse('OH'*3)

def main():
 for d,h,m,r in [(6,14,81,52),(7,18,3,1),(14,38,3,1)]:
  a,b=ray(h,m,r)
  end,fees=run((18*a-1,18*b),W[d])
  assert end==(18*(a//2**d)-1,18*(b//2**d)) and len(fees)==1
 rows=[]
 for p in range(1,81):
  if p%3==0:continue
  a,b=ray(25,81,p);word,n,t=phase_word(p)
  end,fees=run((18*a-1,18*b),word)
  assert end==(9*a-1,9*b) and len(fees)==n<=55
  rows.append([p,t,n,sha256(word.encode()).hexdigest()])
 assert len(rows)==54 and sum(r[2] for r in rows)==1539
 for h,word,drop in [(51,HALF,1),(29,QUARTER,4)]:
  a=b=2**h
  end,fees=run((1+a//8,b//8),word)
  assert end==(1+a//2**(drop+3),b//2**(drop+3))
  assert len(fees)==1 and fees[0][2]==0
 a,b=ray(25,243,17);B=((16*a-2)//27,16*b//27)
 nextB=((16*a*2**324-2)//27,16*b*2**324//27)
 assert run(B,LOW_B)[0]==(1+a//8,b//8)
 assert run((9*B[0]-1,9*B[1]),'OHOO')[0]==(9*a-1,9*b)
 lo=LOW_B+reverse(QUARTER)*81+reverse(LOW_B)
 out,lf=run(B,lo);assert out==nextB and len(lf)==81
 pieces=[reverse(phase_word(a*pow(2,j,81)%81)[0]) for j in range(324)]
 hi='OHOO'+''.join(pieces)+reverse('OHOO')
 out,hf=run((9*B[0]-1,9*B[1]),hi)
 assert out==(9*nextB[0]-1,9*nextB[1])
 c,d=ray(56,3**12,214100);BB=((16*c-2)//27,16*d//27)
 CC=((32768*c-17110)//59049,32768*d//59049)
 assert run(BB,LOW_B)[0]==(1+c//8,d//8)
 assert run(CC,LOW_C)[0]==(1+c//512,d//512)
 assert run((9*CC[0]-1,9*CC[1]),UP_C)[0]==run((9*BB[0]-1,9*BB[1]),'OH')[0]
 old=LOW_B+HALF*6+reverse(LOW_C)+'G'+UP_C+reverse('OH')
 out,of=run(BB,old);assert out==(9*BB[0]-1,9*BB[1])
 assert count(of)=={'0':6,'2':1}
 m=3**12;z=17;states=[]
 for t in range(2187):
  assert z not in states
  states.append(z);z=z*pow(2,324,m)%m
 assert z==17 and set(states)==set(range(17,m,243))
 assert 214100 in states
 arrival=[];target=states.index(214100)
 for i,z in enumerate(states):
  t=(target-i)%2187 or 2187
  assert z*pow(2,324*t,m)%m==214100 and 25+324*t>=56
  arrival.append(t)
 assert sorted(arrival)==list(range(1,2188))
 A=2**30;R=3**10;D=A-R;seed=1240*R
 L='HOHHHOHHHOOHHHOOHHOHOHHHHOOHHH'
 U='OHOOHHHHHOOOOHHHHHHHHHHOOHHHHO'
 assert len(L)==len(U)==30 and L.count('O')==U.count('O')==10
 assert run((178570,144*A),L)==((10,144*R),[])
 assert run((1607129,1296*A),U)==((89,1296*R),[])
 assert R*(D*1240+seed)==A*seed
 assert R*D*A==A*D*R and D%3!=0 and seed%R==0
 assert 1240%2==0 and A%2==0 and 1240%3!=0
 result={'pass':True,'unit_phase_count':len(rows),'phase_gate_counts_sum':1539,
   'upper_primitive_heights':{'6':14,'7':18,'14':38},'uniform_upper_height':25,
   'expansion':{'power':324,'lower_fees':count(lf),'upper_fees':count(hf),
    'lower_sha256':sha256(lo.encode()).hexdigest(),'upper_sha256':sha256(hi.encode()).hexdigest(),
    'upper_word_length':len(hi)},
   'old881':{'height':56,'fees':count(of),'word_sha256':sha256(old.encode()).hexdigest()},
   'ternary_orbit_length':2187,'minimum_arrival_height':349,
   'reset':{'scale':R,'constant':1240,'multiplier':A,'ordinary_clocks':[30,30]},
   'stronger_statement':'Low(0,2) implies every physical Q of height >=25',
   'terminal_region':'2^25 does not divide 17+243k, and 59049 does not divide k',
   'scope':'All cofactor arithmetic; boundary unproved; no original numerical wallet; not a Lean certificate.'}
 print(json.dumps(result,sort_keys=True))
if __name__=='__main__': main()
