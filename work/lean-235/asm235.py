import re,sys
h=open('head.tmpl').read()
h=h.replace("one shortcut\nstep sends `B` to","three shortcut\nsteps send `B` to")
S=dict(TITLE='Profile (2;3,5) from the four rows (2;2,4), (3;0,3), (3;1,4), (3;2,5)',ROW='2;3,5',R='568',M='576',UR='71',US='72',VR='4313',VS='4374',NV='five',
  CLASSDOC='`244 mod 288` (2;2,4), `91 mod 144` (3;0,3), `82 mod 288` (3;1,4), `460 mod 576` (3;2,5)',
  LOWDOC=' No gate of the rows (2;1,3), (2;2,5) or (3;1,3) is used.',
  LOWLOCAL='',KS='3641',TSV='235_from_224.303.314.325.tsv',NS='TriplingProfile235From4',
  ROWS='(2;2,4) (3;0,3) (3;1,4) (3;2,5)',
  INS='n%288 == 244 || n%144 == 91 || n%288 == 82 || n%576 == 460',
  LOWGATEDOC='',LOWGATE='',LOWHYP='',
  RCASES='⟨⟨ka, ks⟩, hr⟩ | ⟨⟨⟨h10, h0⟩, ha⟩, hs⟩',LOWCASE='',
  TARGETPROOF='''  have e0 : Even (568+576*k) := ⟨284+288*k, by ring⟩
  have s0 : shortcutStep (568+576*k) = 284+288*k := by rw [shortcutStep, if_pos e0]; omega
  have e1 : Even (284+288*k) := ⟨142+144*k, by ring⟩
  have s1 : shortcutStep (284+288*k) = 142+144*k := by rw [shortcutStep, if_pos e1]; omega
  have e2 : Even (142+144*k) := ⟨71+72*k, by ring⟩
  have s2 : shortcutStep (142+144*k) = 71+72*k := by rw [shortcutStep, if_pos e2]; omega
  have o3 : ¬Even (5111+5184*k) := by rw [Nat.not_even_iff_odd]; exact ⟨2555+2592*k, by ring⟩
  have s3 : shortcutStep (5111+5184*k) = 7667+7776*k := by rw [shortcutStep, if_neg o3]; omega
  have o4 : ¬Even (7667+7776*k) := by rw [Nat.not_even_iff_odd]; exact ⟨3833+3888*k, by ring⟩
  have s4 : shortcutStep (7667+7776*k) = 11501+11664*k := by rw [shortcutStep, if_neg o4]; omega
  have o5 : ¬Even (11501+11664*k) := by rw [Nat.not_even_iff_odd]; exact ⟨5750+5832*k, by ring⟩
  have s5 : shortcutStep (11501+11664*k) = 17252+17496*k := by rw [shortcutStep, if_neg o5]; omega
  have e6 : Even (17252+17496*k) := ⟨8626+8748*k, by ring⟩
  have s6 : shortcutStep (17252+17496*k) = 8626+8748*k := by rw [shortcutStep, if_pos e6]; omega
  have e7 : Even (8626+8748*k) := ⟨4313+4374*k, by ring⟩
  have s7 : shortcutStep (8626+8748*k) = 4313+4374*k := by rw [shortcutStep, if_pos e7]; omega
  have hb : P (568+576*k) ↔ P (71+72*k) :=
    (s0 ▸ hp _).trans ((s1 ▸ hp _).trans (s2 ▸ hp _))
  have hv : P (9*(568+576*k)-1) ↔ P (4313+4374*k) := by
    rw [show 9*(568+576*k)-1 = 5111+5184*k by omega]
    exact (s3 ▸ hp _).trans ((s4 ▸ hp _).trans ((s5 ▸ hp _).trans ((s6 ▸ hp _).trans (s7 ▸ hp _))))
  show (P (568+576*k) ↔ P (9*(568+576*k)-1)) ↔ _
  rw [hb, hv]''')
foot='''
/-! ## The relative theorem -/

/-- Local form: `QS P B` at a (2;3,5) parent `B = 568 + 576 k` from `QS P c` at the four-row parents
`c < 3641 B` and at the (2;3,5) parents `c < B`. -/
theorem local_step {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (prof : ∀ c, 0 < c → inS c = true → c < 3641*(568+576*k) → QS P c)
    (own : ∀ c, 0 < c → c % 576 = 568 → c < 568+576*k → QS P c) : QS P (568+576*k) :=
  checkS_sound hp rootS 0 1 k acceptedS (by decide) (Nat.mod_one k) ⟨prof, own⟩

/-- Row (2;3,5) from the four rows (2;2,4) (3;0,3) (3;1,4) (3;2,5). -/
theorem relative {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (h : ∀ c, 0 < c → (c%288 = 244 ∨ c%144 = 91 ∨ c%288 = 82 ∨ c%576 = 460) →
      (P c ↔ P (9*c-1))) :
    ∀ k, P (568+576*k) ↔ P (9*(568+576*k)-1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    apply local_step hp k
    · intro c pc hc _
      apply h c pc
      simp only [inS, Bool.or_eq_true, beq_iff_eq] at hc
      omega
    · intro c _ hc hlt
      obtain ⟨j, rfl⟩ : ∃ j, c = 568 + 576*j := ⟨c/576, by omega⟩
      exact ih j (by omega)

#print axioms relative

end CollatzConjecture.TriplingProfile235From4
'''
S['NLEAF']=sys.argv[1]
h=re.sub(r'@([A-Z]+)@',lambda m:S[m.group(1)],h)
assert '@' not in h.replace('@mali','')
full=h+open(sys.argv[2]).read()+foot
open('TriplingProfile235From4.lean','w').write(full)
print(len(full))
