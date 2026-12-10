import re,sys
NS='TriplingProfile325From3'
h=open('head.tmpl').read()
h=h.replace("one shortcut\nstep sends `B` to","two shortcut\nsteps send `B` to")
h=h.replace("Credit: cover\n`@TSV@` and its exact Python checker by the Fable worker of @mali (findings n-2bbf8ad1c5, attachment n-f59b6f9ec9);\nthe checker layout",
 "Credit: the relative cover\n`@TSV@` (cover 14 of findings n-8fa8b0033b, a link of the chain in n-493c7d15b5) and its exact\nPython checker; the checker layout")
assert 'n-8fa8b0033b' in h
h=h.replace("/-! # @TITLE@","/-! # @TITLE@: core\n\nThis module holds the checker and its soundness; the certificate is in `@NS@A`, `@NS@B`\nand `rootS`, `acceptedS`, `local_step`, `relative` are in `@NS@`.")
S=dict(TITLE='Profile (3;2,5) from the three rows (2;2,4), (3;0,3), (3;1,4)',ROW='3;2,5',R='460',M='576',UR='115',US='144',VR='3493',VS='4374',NV='five',
  CLASSDOC='`244 mod 288` (2;2,4), `91 mod 144` (3;0,3), `82 mod 288` (3;1,4)',
  LOWDOC=' No other row is used.',
  LOWLOCAL='',KS='3641',TSV='325_from_224.303.314.tsv',NS=NS,
  ROWS='(2;2,4) (3;0,3) (3;1,4)',
  INS='n%288 == 244 || n%144 == 91 || n%288 == 82',
  LOWGATEDOC='',LOWGATE='',LOWHYP='',
  RCASES='⟨⟨ka, ks⟩, hr⟩ | ⟨⟨⟨h10, h0⟩, ha⟩, hs⟩',LOWCASE='',NLEAF='667',
  TARGETPROOF='''  have e0 : Even (460+576*k) := ⟨230+288*k, by ring⟩
  have s0 : shortcutStep (460+576*k) = 230+288*k := by rw [shortcutStep, if_pos e0]; omega
  have e1 : Even (230+288*k) := ⟨115+144*k, by ring⟩
  have s1 : shortcutStep (230+288*k) = 115+144*k := by rw [shortcutStep, if_pos e1]; omega
  have o2 : ¬Even (4139+5184*k) := by rw [Nat.not_even_iff_odd]; exact ⟨2069+2592*k, by ring⟩
  have s2 : shortcutStep (4139+5184*k) = 6209+7776*k := by rw [shortcutStep, if_neg o2]; omega
  have o3 : ¬Even (6209+7776*k) := by rw [Nat.not_even_iff_odd]; exact ⟨3104+3888*k, by ring⟩
  have s3 : shortcutStep (6209+7776*k) = 9314+11664*k := by rw [shortcutStep, if_neg o3]; omega
  have e4 : Even (9314+11664*k) := ⟨4657+5832*k, by ring⟩
  have s4 : shortcutStep (9314+11664*k) = 4657+5832*k := by rw [shortcutStep, if_pos e4]; omega
  have o5 : ¬Even (4657+5832*k) := by rw [Nat.not_even_iff_odd]; exact ⟨2328+2916*k, by ring⟩
  have s5 : shortcutStep (4657+5832*k) = 6986+8748*k := by rw [shortcutStep, if_neg o5]; omega
  have e6 : Even (6986+8748*k) := ⟨3493+4374*k, by ring⟩
  have s6 : shortcutStep (6986+8748*k) = 3493+4374*k := by rw [shortcutStep, if_pos e6]; omega
  have hb : P (460+576*k) ↔ P (115+144*k) :=
    (s0 ▸ hp _).trans (s1 ▸ hp _)
  have hv : P (9*(460+576*k)-1) ↔ P (3493+4374*k) := by
    rw [show 9*(460+576*k)-1 = 4139+5184*k by omega]
    exact (s2 ▸ hp _).trans ((s3 ▸ hp _).trans ((s4 ▸ hp _).trans ((s5 ▸ hp _).trans (s6 ▸ hp _))))
  show (P (460+576*k) ↔ P (9*(460+576*k)-1)) ↔ _
  rw [hb, hv]''')
h=re.sub(r'@([A-Z]+)@',lambda m:S[m.group(1)],h)
assert '@' not in h.replace('@mali','')
core=h+'\nend CollatzConjecture.%s\n'%NS
cert=open('cert325.lean').read()
parts=re.split(r'\n(?=def c\d+ : SevenTree)',cert)
pre,chunks=parts[0],parts[1:]
last=chunks[-1]; i=last.index('\n/-- The residue tree'); chunks[-1]=last[:i]; rootpart=last[i:]
tot=sum(map(len,chunks)); acc=0; A=[];B=[]
for c in chunks:
    (A if acc<tot/2 else B).append(c); acc+=len(c)
def chunkmod(name,cs,lo,hi):
    return ('import Mathlib\nimport Collatz.Community.Ledger.%sCore\n\n/-! # Profile (3;2,5) from three rows: certificate chunks c%d..c%d\n\nPart of the Lean replay of the relative cover `325_from_224.303.314.tsv` (see `%sCore`). Each `okN` checks\none subtree of the residue tree over `k` with `checkS` by kernel evaluation. -/\n\nnamespace CollatzConjecture.%s\n\n'%(NS,lo,hi,NS,NS)
      +'\n'.join(cs)+'\nend CollatzConjecture.%s\n'%NS)
nA=len(A)
fa=chunkmod('A',A,0,nA-1); fb=chunkmod('B',B,nA,len(chunks)-1)
foot=open('foot.tmpl').read()
final=('import Mathlib\nimport Collatz.Community.Ledger.%sA\nimport Collatz.Community.Ledger.%sB\n\n/-! # Profile (3;2,5) from the three rows (2;2,4), (3;0,3), (3;1,4)\n\n`relative`: for every `T`-invariant `P`, if `QS P c` holds at every positive `c` in the classes\n`244 mod 288` (2;2,4), `91 mod 144` (3;0,3), `82 mod 288` (3;1,4), then `QS P (460 + 576 k)` for every `k`.\nNo other row is used. The checker is in `%sCore`, the certificate (%d leaves, Lean replay of the relative cover\n`325_from_224.303.314.tsv`, cover 14 of findings n-8fa8b0033b) in `%sA` and `%sB`. -/\n\nnamespace CollatzConjecture.%s\nopen TriplingAffineRoute TriplingTowerForkRoute\n'%(NS,NS,NS,667,NS,NS,NS)
       +rootpart+foot)
for n,t in (('Core',core),('A',fa),('B',fb),('',final)): open(NS+n+'.lean','w').write(t); print(n,len(t))
# scratch: core body + smallest chunk + final foot with sorry
sm=min(chunks,key=len)
body=core.rsplit('\nend ',1)[0]
scr=body+'\n'+sm+'\ndef rootS : SevenTree := .leaf 0 0\ntheorem acceptedS : checkS rootS 0 1 = true := sorry\n'+foot
open('scratch.lean','w').write(scr); print('scratch',len(scr),sm[:12])
