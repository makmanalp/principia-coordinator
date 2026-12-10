import sys
which=sys.argv[1]
nolow = which=='313n'
if nolow: which='313'
h=open('head.tmpl').read()
if which=='313':
    S=dict(TITLE='Profile (3;1,3) from five rows, with (2;2,5) gates only below B/152',ROW='3;1,3',R='118',M='288',UR='59',US='144',VR='199',VS='486',NV='four',
      CLASSDOC='`244 mod 288` (2;2,4), `568 mod 576` (2;3,5), `91 mod 144` (3;0,3), `82 mod 288` (3;1,4), `460 mod 576` (3;2,5),\nand `28 mod 288` (2;2,5)',
      LOWDOC=' The (2;2,5) gates are used only at parents `c` with `152 c < B`, the bound under\nwhich the landed (2;2,5) charge allows them.',
      LOWLOCAL=', at the (2;2,5) parents `c` with `152 c < B`,',KS='3073',TSV='c313_low225.tsv',NS='TriplingProfile313Low225',
      ROWS='(2;2,4) (2;3,5) (3;0,3) (3;1,4) (3;2,5)',
      INS='n%288 == 244 || n%576 == 568 || n%144 == 91 || n%288 == 82 || n%576 == 460',
      LOWGATEDOC=', or every value a (2;2,5) parent `c` with `152 c < B`',
      LOWGATE=' ||\n  (decide (x.1 % 288 = 28) && decide (x.2 % 288 = 0) && decide (152*x.1 < pa) && decide (152*x.2 ≤ ps))',
      LOWHYP='\n  low : ∀ c, 0 < c → c % 288 = 28 → 152*c < B → QS P c',
      RCASES='(⟨⟨ka, ks⟩, hr⟩ | ⟨⟨⟨h10, h0⟩, ha⟩, hs⟩) | ⟨⟨⟨l28, l0⟩, la⟩, ls⟩',
      LOWCASE='''
  · have hm : (a + s*t) % 288 = 28 := by
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero l0
      rw [hq, Nat.mul_assoc, Nat.add_mul_mod_self_left]; exact l28
    have : 152*(s*t) ≤ ps*t := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right t ls
    exact H.low _ pos hm (by omega)''',
      TARGETPROOF='''  have e0 : Even (118+288*k) := ⟨59+144*k, by ring⟩
  have s0 : shortcutStep (118+288*k) = 59+144*k := by rw [shortcutStep, if_pos e0]; omega
  have o1 : ¬Even (1061+2592*k) := by rw [Nat.not_even_iff_odd]; exact ⟨530+1296*k, by ring⟩
  have s1 : shortcutStep (1061+2592*k) = 1592+3888*k := by rw [shortcutStep, if_neg o1]; omega
  have e2 : Even (1592+3888*k) := ⟨796+1944*k, by ring⟩
  have s2 : shortcutStep (1592+3888*k) = 796+1944*k := by rw [shortcutStep, if_pos e2]; omega
  have e3 : Even (796+1944*k) := ⟨398+972*k, by ring⟩
  have s3 : shortcutStep (796+1944*k) = 398+972*k := by rw [shortcutStep, if_pos e3]; omega
  have e4 : Even (398+972*k) := ⟨199+486*k, by ring⟩
  have s4 : shortcutStep (398+972*k) = 199+486*k := by rw [shortcutStep, if_pos e4]; omega
  have hb : P (118+288*k) ↔ P (59+144*k) := s0 ▸ hp _
  have hv : P (9*(118+288*k)-1) ↔ P (199+486*k) := by
    rw [show 9*(118+288*k)-1 = 1061+2592*k by omega]
    exact (s1 ▸ hp _).trans ((s2 ▸ hp _).trans ((s3 ▸ hp _).trans (s4 ▸ hp _)))
  show (P (118+288*k) ↔ P (9*(118+288*k)-1)) ↔ _
  rw [hb, hv]''')
    foot='''
/-! ## The relative theorem -/

/-- Local form: `QS P B` at a (3;1,3) parent `B = 118 + 288 k` from `QS P c` at the five-row parents
`c < 3073 B`, at the (2;2,5) parents `c` with `152 c < B`, and at the (3;1,3) parents `c < B`. -/
theorem local_step {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (prof : ∀ c, 0 < c → inS c = true → c < 3073*(118+288*k) → QS P c)
    (own : ∀ c, 0 < c → c % 288 = 118 → c < 118+288*k → QS P c)
    (low : ∀ c, 0 < c → c % 288 = 28 → 152*c < 118+288*k → QS P c) : QS P (118+288*k) :=
  checkS_sound hp rootS 0 1 k acceptedS (by decide) (Nat.mod_one k) ⟨prof, own, low⟩

/-- Row (3;1,3) from the rows (2;2,4) (2;3,5) (3;0,3) (3;1,4) (3;2,5) and (2;2,5) (the last used only below
`B / 152`, see `local_step`). -/
theorem relative {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ c, 0 < c → (c%288 = 244 ∨ c%576 = 568 ∨ c%144 = 91 ∨ c%288 = 82 ∨ c%576 = 460 ∨ c%288 = 28) →
      (P c ↔ P (9*c-1))) :
    ∀ k, P (118+288*k) ↔ P (9*(118+288*k)-1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    apply local_step hp k
    · intro c pc hc _
      apply h c pc
      simp only [inS, Bool.or_eq_true, beq_iff_eq] at hc
      omega
    · intro c _ hc hlt
      obtain ⟨j, rfl⟩ : ∃ j, c = 118 + 288*j := ⟨c/288, by omega⟩
      exact ih j (by omega)
    · intro c pc hc _
      exact h c pc (by omega)

#print axioms relative

end CollatzConjecture.TriplingProfile313Low225
'''
else:
    S=dict(TITLE='Profile (2;1,3) from six rows, without the (2;2,5) row',ROW='2;1,3',R='46',M='144',UR='23',US='72',VR='155',VS='486',NV='three',
      CLASSDOC='`244 mod 288` (2;2,4), `568 mod 576` (2;3,5), `91 mod 144` (3;0,3), `118 mod 288` (3;1,3), `82 mod 288` (3;1,4),\n`460 mod 576` (3;2,5)',
      LOWDOC=' No gate of the row (2;2,5) (`28 mod 288`) is used.',
      LOWLOCAL='',KS='2308',TSV='c213_no225.tsv',NS='TriplingProfile213No225',
      ROWS='(2;2,4) (2;3,5) (3;0,3) (3;1,3) (3;1,4) (3;2,5)',
      INS='n%288 == 244 || n%576 == 568 || n%144 == 91 || n%288 == 118 || n%288 == 82 || n%576 == 460',
      LOWGATEDOC='',LOWGATE='',LOWHYP='',
      RCASES='⟨⟨ka, ks⟩, hr⟩ | ⟨⟨⟨h10, h0⟩, ha⟩, hs⟩',LOWCASE='',
      TARGETPROOF='''  have e0 : Even (46+144*k) := ⟨23+72*k, by ring⟩
  have s0 : shortcutStep (46+144*k) = 23+72*k := by rw [shortcutStep, if_pos e0]; omega
  have o1 : ¬Even (413+1296*k) := by rw [Nat.not_even_iff_odd]; exact ⟨206+648*k, by ring⟩
  have s1 : shortcutStep (413+1296*k) = 620+1944*k := by rw [shortcutStep, if_neg o1]; omega
  have e2 : Even (620+1944*k) := ⟨310+972*k, by ring⟩
  have s2 : shortcutStep (620+1944*k) = 310+972*k := by rw [shortcutStep, if_pos e2]; omega
  have e3 : Even (310+972*k) := ⟨155+486*k, by ring⟩
  have s3 : shortcutStep (310+972*k) = 155+486*k := by rw [shortcutStep, if_pos e3]; omega
  have hb : P (46+144*k) ↔ P (23+72*k) := s0 ▸ hp _
  have hv : P (9*(46+144*k)-1) ↔ P (155+486*k) := by
    rw [show 9*(46+144*k)-1 = 413+1296*k by omega]
    exact (s1 ▸ hp _).trans ((s2 ▸ hp _).trans (s3 ▸ hp _))
  show (P (46+144*k) ↔ P (9*(46+144*k)-1)) ↔ _
  rw [hb, hv]''')
    foot='''
/-! ## The relative theorem -/

/-- Local form: `QS P B` at a (2;1,3) parent `B = 46 + 144 k` from `QS P c` at the six-row parents
`c < 2308 B` and at the (2;1,3) parents `c < B`. -/
theorem local_step {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (prof : ∀ c, 0 < c → inS c = true → c < 2308*(46+144*k) → QS P c)
    (own : ∀ c, 0 < c → c % 144 = 46 → c < 46+144*k → QS P c) : QS P (46+144*k) :=
  checkS_sound hp rootS 0 1 k acceptedS (by decide) (Nat.mod_one k) ⟨prof, own⟩

/-- Row (2;1,3) from the six rows (2;2,4) (2;3,5) (3;0,3) (3;1,3) (3;1,4) (3;2,5); no (2;2,5) hypothesis. -/
theorem relative {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ c, 0 < c → (c%288 = 244 ∨ c%576 = 568 ∨ c%144 = 91 ∨ c%288 = 118 ∨ c%288 = 82 ∨ c%576 = 460) →
      (P c ↔ P (9*c-1))) :
    ∀ k, P (46+144*k) ↔ P (9*(46+144*k)-1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    apply local_step hp k
    · intro c pc hc _
      apply h c pc
      simp only [inS, Bool.or_eq_true, beq_iff_eq] at hc
      omega
    · intro c _ hc hlt
      obtain ⟨j, rfl⟩ : ∃ j, c = 46 + 144*j := ⟨c/144, by omega⟩
      exact ih j (by omega)

#print axioms relative

end CollatzConjecture.TriplingProfile213No225
'''
if nolow:
    S.update(TITLE='Profile (3;1,3) from five rows, without the (2;2,5) row',CLASSDOC=S['CLASSDOC'].replace(',\nand `28 mod 288` (2;2,5)',''),
      LOWDOC=' No gate of the row (2;2,5) (`28 mod 288`) is used.',LOWLOCAL='',TSV='c313_no225.tsv',NS='TriplingProfile313No225',
      LOWGATEDOC='',LOWGATE='',LOWHYP='',RCASES='⟨⟨ka, ks⟩, hr⟩ | ⟨⟨⟨h10, h0⟩, ha⟩, hs⟩',LOWCASE='')
    foot=foot.replace(', at the (2;2,5) parents `c` with `152 c < B`,',' and').replace('\n    (low : ∀ c, 0 < c → c % 288 = 28 → 152*c < 118+288*k → QS P c)','')
    foot=foot.replace('''
    (low : ∀ c, 0 < c → c % 288 = 28 → 152*c < 118+288*k → QS P c)''','').replace('⟨prof, own, low⟩','⟨prof, own⟩')
    foot=foot.replace(''' and (2;2,5) (the last used only below
`B / 152`, see `local_step`). -/''','''; no (2;2,5) hypothesis. -/''').replace(' ∨ c%288 = 28)',')')
    foot=foot.replace('''
    · intro c pc hc _
      exact h c pc (by omega)''','').replace('Low225','No225')
import re
S['NLEAF']=sys.argv[2]
def sub(m): return S[m.group(1)]
h=re.sub(r'@([A-Z]+)@',sub,h)
assert '@' not in h.replace('@mali','')
open('core%s.lean'%sys.argv[1],'w').write(h+foot)
open('full%s.lean'%sys.argv[1],'w').write(h+open(sys.argv[3]).read()+foot)
print(len(h+foot), len(h+open('cert%s.lean'%which).read()+foot))
