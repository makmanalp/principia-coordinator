import sys, math, collections
from fractions import Fraction
fn=sys.argv[1]; p=int(sys.argv[2]); q=int(sys.argv[3]); P=(1<<p)*3**q
tot=collections.Counter(); safe=collections.Counter(); M=0
for ln in open(fn):
    if ln.startswith('M '): M+=1
    if not ln.startswith('D '): continue
    _,t0,kind,i,ca,cb,cl=ln.split(); ca=int(ca); cb=int(cb)
    tot[cl]+=1
    h0=(ca-82)//288; sb=cb//288; g=math.gcd(sb,32768)
    if h0%g!=20871%g: safe[cl]+=1
print('cells',P,'merged',M,'share',M/P)
for c in sorted(tot): print(c,tot[c],'special-free',safe[c],'share of class %.5f'%(safe[c]/P))
print('all special-free',sum(safe.values()),'%.5f'%(sum(safe.values())/P), 'o25+o1+o26 %.5f'%((safe['o25']+safe['o1']+safe['o26'])/P))
