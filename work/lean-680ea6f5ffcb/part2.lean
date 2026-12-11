
/-! ## The complete-pulse count: at most two cuts per output -/

theorem complete_same {h l r j j' : ℕ} {v v' X X' : List Bool}
    (hp : (j, v) ∈ complete h l) (hX : X ∈ Xset r)
    (hp' : (j', v') ∈ complete h l) (hX' : X' ∈ Xset r)
    (he : W h j v X = W h j' v' X') : j' ≤ j + 1 ∧ (j = j' → v = v' ∧ X = X') := by
  obtain ⟨hal, hXl, hdec, hWl, hjl, -, -, hlb⟩ := complete_facts hp hX
  obtain ⟨hal', hXl', hdec', hWl', hjl', -, hhi', -⟩ := complete_facts hp' hX'
  refine ⟨?_, ?_⟩
  · by_contra hc
    have h1 := hlb j' (by rw [hWl]; omega) (by omega)
    rw [he] at h1
    have := num_gap
    linarith
  · intro hjj
    subst hjj
    unfold W at he
    obtain ⟨ha, he2⟩ := List.append_inj he (by rw [hal, hal'])
    obtain ⟨hXX, ht⟩ := List.append_inj he2 (by rw [hXl, hXl'])
    refine ⟨?_, hXX⟩
    rw [hdec, hdec', ha, ht]

theorem card_le_two_of_close (S : Finset ℕ) (hS : ∀ x ∈ S, ∀ y ∈ S, x ≤ y + 1) :
    S.card ≤ 2 := by
  rcases S.eq_empty_or_nonempty with hS0 | hne
  · simp [hS0]
  · have hsub : S ⊆ Finset.Icc (S.min' hne) (S.min' hne + 1) := by
      intro y hy
      rw [Finset.mem_Icc]
      exact ⟨S.min'_le y hy, hS y hy _ (S.min'_mem hne)⟩
    calc S.card ≤ (Finset.Icc (S.min' hne) (S.min' hne + 1)).card := Finset.card_le_card hsub
      _ = 2 := by rw [Nat.card_Icc]; omega

/-- The output word `z = P1^h · v[1..j] · X · v[j+5+h..l]`. -/
def splice (h : ℕ) (q : (ℕ × List Bool) × List Bool) : List Bool :=
  pre h ++ W h q.1.1 q.1.2 q.2

/-- Complete-pulse splice: `#configurations(l) · |X_r| ≤ 2 · b_h(n)` when `r = n - 8 - l`. -/
theorem complete_mul_le (h n l r : ℕ) (hn : l + 8 + r = n) :
    (complete h l).card * (Xset r).card ≤ 2 * (bSet h n).card := by
  rw [← Finset.card_product]
  have himg : (complete h l ×ˢ Xset r).image (splice h) ⊆ bSet h n := by
    intro z hz
    obtain ⟨⟨⟨j, v⟩, X⟩, hq, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_product] at hq
    obtain ⟨-, -, -, hWl, hjl, hgood, -, -⟩ := complete_facts hq.1 hq.2
    simp only [bSet, Finset.mem_filter, mem_words]
    refine ⟨?_, W h j v X, rfl, hgood⟩
    simp only [splice, List.length_append, length_pre, hWl]
    omega
  have hfib : ∀ b ∈ (complete h l ×ˢ Xset r).image (splice h),
      ((complete h l ×ˢ Xset r).filter (fun x => splice h x = b)).card ≤ 2 := by
    intro b _
    have hinj : Set.InjOn (fun q : (ℕ × List Bool) × List Bool => q.1.1)
        ((complete h l ×ˢ Xset r).filter (fun x => splice h x = b) : Set _) := by
      rintro ⟨⟨j, v⟩, X⟩ hq ⟨⟨j', v'⟩, X'⟩ hq' hjj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq hq'
      simp only at hjj
      have he0 := hq.2.trans hq'.2.symm
      simp only [splice] at he0
      have he : W h j v X = W h j' v' X' := List.append_cancel_left he0
      obtain ⟨hv, hXX⟩ := (complete_same hq.1.1 hq.1.2 hq'.1.1 hq'.1.2 he).2 hjj
      simp only [Prod.mk.injEq]
      exact ⟨⟨hjj, hv⟩, hXX⟩
    rw [← Finset.card_image_of_injOn hinj]
    apply card_le_two_of_close
    intro x hx y hy
    obtain ⟨⟨⟨j, v⟩, X⟩, hq, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨⟨⟨j', v'⟩, X'⟩, hq', rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_filter, Finset.mem_product] at hq hq'
    have he0 := hq'.2.trans hq.2.symm
    simp only [splice] at he0
    have he : W h j' v' X' = W h j v X := List.append_cancel_left he0
    exact (complete_same hq'.1.1 hq'.1.2 hq.1.1 hq.1.2 he).1
  calc (complete h l ×ˢ Xset r).card
      ≤ 2 * ((complete h l ×ˢ Xset r).image (splice h)).card :=
        Finset.card_le_mul_card_image _ 2 hfib
    _ ≤ 2 * (bSet h n).card := Nat.mul_le_mul_left _ (Finset.card_le_card himg)

/-! ## Marker counts `|X_9| ≥ 43`, `|X_10| ≥ 141`, `|X_11| ≥ 194` -/

/-- The marker word `1111 · (binary digits of m, most significant first)`. -/
def toX (r m : ℕ) : List Bool :=
  [true, true, true, true] ++ (List.range r).map (fun i => decide (m / 2 ^ (r - 1 - i) % 2 = 1))

/-- A Boolean, integer-only check of membership in `X_r`. -/
def chk (r : ℕ) (X : List Bool) : Bool :=
  (X.length == r + 4) && (X.take 4 == [true, true, true, true]) &&
  (List.range (r + 1)).all
    (fun k => decide (9 * 2 ^ (k + 4) ≤ 4 * 3 ^ ((X.take (k + 4)).count true))) &&
  decide (2187 * 2 ^ X.length ≤ 256 * 3 ^ (X.count true))

theorem chk_sound {r : ℕ} {X : List Bool} (hc : chk r X = true) : X ∈ Xset r := by
  simp only [chk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hl, h4⟩, hall⟩, ht⟩ := hc
  simp only [Xset, Finset.mem_filter, mem_words]
  refine ⟨hl, h4, fun i hi1 hi2 => ?_, ?_⟩
  · have h1 := hall (i - 4) (by omega)
    rw [show i - 4 + 4 = i by omega] at h1
    have hlen : (X.take i).length = i := by simp [List.length_take]; omega
    have h2 := le_ratio_of_nat (w := X.take i) (p := 9) (q := 4) (by norm_num)
      (by rw [hlen]; exact h1)
    simpa using h2
  · have h2 := le_ratio_of_nat (w := X) (p := 2187) (q := 256) (by norm_num) ht
    simpa using h2

theorem marker_card (r : ℕ) (L : List ℕ) (hnd : (L.map (toX r)).Nodup)
    (hc : ∀ X ∈ L.map (toX r), chk r X = true) : L.length ≤ (Xset r).card := by
  have e : ((L.map (toX r)).toFinset).card = L.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  rw [← e]
  apply Finset.card_le_card
  intro X hX
  rw [List.mem_toFinset] at hX
  exact chk_sound (hc X hX)

/-- Tail masks of the marker words of length 13, found by exact replay. -/
def masks9 : List ℕ := [223, 239, 247, 251, 253, 254, 255, 351, 367, 375, 379, 381, 382, 383, 415, 431, 439, 443, 445, 446, 447, 463, 471, 475, 477, 478, 479, 487, 491, 493, 494, 495, 499, 501, 502, 503, 505, 506, 507, 508, 509, 510, 511]

/-- Tail masks of the marker words of length 14, found by exact replay. -/
def masks10 : List ℕ := [439, 443, 445, 446, 447, 471, 475, 477, 478, 479, 487, 491, 493, 494, 495, 499, 501, 502, 503, 505, 506, 507, 508, 509, 510, 511, 695, 699, 701, 702, 703, 727, 731, 733, 734, 735, 743, 747, 749, 750, 751, 755, 757, 758, 759, 761, 762, 763, 764, 765, 766, 767, 823, 827, 829, 830, 831, 855, 859, 861, 862, 863, 871, 875, 877, 878, 879, 883, 885, 886, 887, 889, 890, 891, 892, 893, 894, 895, 919, 923, 925, 926, 927, 935, 939, 941, 942, 943, 947, 949, 950, 951, 953, 954, 955, 956, 957, 958, 959, 967, 971, 973, 974, 975, 979, 981, 982, 983, 985, 986, 987, 988, 989, 990, 991, 995, 997, 998, 999, 1001, 1002, 1003, 1004, 1005, 1006, 1007, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 1023]

/-- Tail masks of the marker words of length 15, found by exact replay. -/
def masks11 : List ℕ := [879, 887, 891, 893, 894, 895, 943, 951, 955, 957, 958, 959, 975, 983, 987, 989, 990, 991, 999, 1003, 1005, 1006, 1007, 1011, 1013, 1014, 1015, 1017, 1018, 1019, 1020, 1021, 1022, 1023, 1391, 1399, 1403, 1405, 1406, 1407, 1455, 1463, 1467, 1469, 1470, 1471, 1487, 1495, 1499, 1501, 1502, 1503, 1511, 1515, 1517, 1518, 1519, 1523, 1525, 1526, 1527, 1529, 1530, 1531, 1532, 1533, 1534, 1535, 1647, 1655, 1659, 1661, 1662, 1663, 1711, 1719, 1723, 1725, 1726, 1727, 1743, 1751, 1755, 1757, 1758, 1759, 1767, 1771, 1773, 1774, 1775, 1779, 1781, 1782, 1783, 1785, 1786, 1787, 1788, 1789, 1790, 1791, 1839, 1847, 1851, 1853, 1854, 1855, 1871, 1879, 1883, 1885, 1886, 1887, 1895, 1899, 1901, 1902, 1903, 1907, 1909, 1910, 1911, 1913, 1914, 1915, 1916, 1917, 1918, 1919, 1935, 1943, 1947, 1949, 1950, 1951, 1959, 1963, 1965, 1966, 1967, 1971, 1973, 1974, 1975, 1977, 1978, 1979, 1980, 1981, 1982, 1983, 1991, 1995, 1997, 1998, 1999, 2003, 2005, 2006, 2007, 2009, 2010, 2011, 2012, 2013, 2014, 2015, 2019, 2021, 2022, 2023, 2025, 2026, 2027, 2028, 2029, 2030, 2031, 2033, 2034, 2035, 2036, 2037, 2038, 2039, 2040, 2041, 2042, 2043, 2044, 2045, 2046, 2047]

theorem marker_nine : 43 ≤ (Xset 9).card :=
  calc 43 = masks9.length := by decide
    _ ≤ (Xset 9).card := marker_card 9 masks9 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem marker_ten : 141 ≤ (Xset 10).card :=
  calc 141 = masks10.length := by decide
    _ ≤ (Xset 10).card := marker_card 10 masks10 (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem marker_eleven : 194 ≤ (Xset 11).card :=
  calc 194 = masks11.length := by decide
    _ ≤ (Xset 11).card := marker_card 11 masks11 (by decide +kernel) (by decide +kernel)

/-- Weighted two-preimage bound summed over the three payer lengths:
`Σ_l #complete(l) ≤ 2(1/43 + 1/141 + 1/194) b_h(n) = (41759/588111) b_h(n)`. -/
theorem complete_sum (h n : ℕ) (hn : 19 ≤ n) :
    ((complete h (n - 19)).card + (complete h (n - 18)).card + (complete h (n - 17)).card : ℚ)
      ≤ 41759 / 588111 * (bSet h n).card := by
  have c1 := complete_mul_le h n (n - 19) 11 (by omega)
  have c2 := complete_mul_le h n (n - 18) 10 (by omega)
  have c3 := complete_mul_le h n (n - 17) 9 (by omega)
  have d1 : (complete h (n - 19)).card * 194 ≤ 2 * (bSet h n).card :=
    (Nat.mul_le_mul_left _ marker_eleven).trans c1
  have d2 : (complete h (n - 18)).card * 141 ≤ 2 * (bSet h n).card :=
    (Nat.mul_le_mul_left _ marker_ten).trans c2
  have d3 : (complete h (n - 17)).card * 43 ≤ 2 * (bSet h n).card :=
    (Nat.mul_le_mul_left _ marker_nine).trans c3
  have e1 : ((complete h (n - 19)).card : ℚ) * 194 ≤ 2 * (bSet h n).card := by exact_mod_cast d1
  have e2 : ((complete h (n - 18)).card : ℚ) * 141 ≤ 2 * (bSet h n).card := by exact_mod_cast d2
  have e3 : ((complete h (n - 17)).card : ℚ) * 43 ≤ 2 * (bSet h n).card := by exact_mod_cast d3
  linarith

/-! ## The partial-pulse case: `1011` visible, `d ∈ 1..11` final pulse odds missing -/

open Classical in
/-- Partial-pulse configurations at payer length `l`: the payer word after the hit clock `j`
is the visible part `1011 1^(l-j-4)` of the prescribed segment, with
`d = j + 4 + h - l ∈ [1, 11]` prescribed odds beyond the payer width. -/
noncomputable def partialSet (h l : ℕ) : Finset (ℕ × List Bool) :=
  ((range (l + 1)) ×ˢ words l).filter (fun p =>
    (∀ i ≤ p.1, 1 - 1 / 2 ^ 20 ≤ ratio (p.2.take i)) ∧
    9 * K * em ≤ ratio (p.2.take p.1) ∧
    p.1 + 4 ≤ l ∧ l < p.1 + 4 + h ∧ p.1 + 4 + h ≤ l + 11 ∧
    p.2.drop p.1 = [true, false, true, true] ++ List.replicate (l - p.1 - 4) true)

open Classical in
/-- The partial configurations with a fixed number `d` of missing pulse odds. -/
noncomputable def partialD (h l d : ℕ) : Finset (ℕ × List Bool) :=
  (partialSet h l).filter (fun p => p.1 + 4 + h = l + d)

/-- Output of the partial case: `P1^h · v[1..j] · s`. -/
def pmap (h : ℕ) (q : (ℕ × List Bool) × List Bool) : List Bool :=
  pre h ++ (q.1.2.take q.1.1 ++ q.2)

theorem partial_lb {a s : List Bool} (ha : 9 * K * em ≤ ratio a) (hs : s.length ≤ 14) :
    16 ≤ ratio a * ratio s := by
  have h1 := half_pow_le_ratio s
  have h2 : (1 / 2 : ℚ) ^ 14 ≤ (1 / 2) ^ s.length :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hs
  have h3 : 9 * K * em * (1 / 2) ^ 14 ≤ ratio a * ratio s :=
    mul_le_mul ha (h2.trans h1) (by positivity) (ratio_pos a).le
  linarith [num_partial]

/-- For fixed `l, d`: `#partial(l, d) · 2^(R_l + 4 - d) ≤ b_h(n)`. -/
theorem partialD_mul_le (h n l R d : ℕ) (hn : l + 8 + R = n) (hR : R ≤ 11) (hd : d ≤ R + 4) :
    (partialD h l d).card * 2 ^ (R + 4 - d) ≤ (bSet h n).card := by
  rw [← card_words (R + 4 - d), ← Finset.card_product]
  have hinj : Set.InjOn (pmap h)
      ((partialD h l d ×ˢ words (R + 4 - d) : Finset _) : Set ((ℕ × List Bool) × List Bool)) := by
    rintro ⟨⟨j, v⟩, s⟩ hq ⟨⟨j', v'⟩, s'⟩ hq' he
    rw [Finset.mem_coe, Finset.mem_product] at hq hq'
    simp only [partialD, partialSet, Finset.mem_filter, Finset.mem_product,
      Finset.mem_range, mem_words] at hq hq'
    obtain ⟨⟨⟨⟨hj, hvl⟩, -, -, hj4, -, -, hdrop⟩, hd1⟩, hsl⟩ := hq
    obtain ⟨⟨⟨⟨hj', hvl'⟩, -, -, hj4', -, -, hdrop'⟩, hd1'⟩, hsl'⟩ := hq'
    have hjj : j = j' := by omega
    subst hjj
    have he' : v.take j ++ s = v'.take j ++ s' := by
      simp only [pmap] at he
      exact List.append_cancel_left he
    obtain ⟨ha, hs⟩ := List.append_inj he' (by simp [List.length_take]; omega)
    have hv : v = v' := by
      rw [← List.take_append_drop j v, ← List.take_append_drop j v', ha, hdrop, hdrop']
    rw [hv, hs]
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro z hz
  obtain ⟨⟨⟨j, v⟩, s⟩, hq, rfl⟩ := Finset.mem_image.mp hz
  simp only [partialD, partialSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    mem_words] at hq
  obtain ⟨⟨⟨⟨hj, hvl⟩, hpre, hlo, hj4, hlt, -, -⟩, hd1⟩, hsl⟩ := hq
  have hal : (v.take j).length = j := by simp [List.length_take]; omega
  simp only [bSet, Finset.mem_filter, mem_words]
  refine ⟨?_, v.take j ++ s, rfl, ?_⟩
  · simp only [pmap, List.length_append, length_pre, hal, hsl]
    omega
  unfold goodTail
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [ratio_take_append]
    by_cases h1 : i ≤ j
    · rw [(show i - (v.take j).length = 0 by omega), List.take_zero, ratio_nil, mul_one,
        List.take_take, Nat.min_eq_left h1]
      exact num_mu.trans (hpre i h1)
    · rw [List.take_of_length_le (by omega : (v.take j).length ≤ i)]
      have := partial_lb (s := s.take (i - (v.take j).length)) hlo
        (by simp [List.length_take]; omega)
      linarith
  · rw [ratio_append]
    exact partial_lb hlo (by omega)

/-- Summed over `d ∈ 1..11` at one payer length. -/
theorem partial_card_le (h n l R : ℕ) (hn : l + 8 + R = n) (hR7 : 7 ≤ R) (hR : R ≤ 11) :
    ((partialSet h l).card : ℚ) ≤
      (∑ e ∈ range 11, (1 : ℚ) / 2 ^ (R + 3 - e)) * (bSet h n).card := by
  have hsplit : (partialSet h l).card = ∑ e ∈ range 11, (partialD h l (e + 1)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p => p.1 + 4 + h - l - 1) (t := range 11)]
    · apply Finset.sum_congr rfl
      intro e _
      unfold partialD
      congr 1
      apply Finset.filter_congr
      intro p hp
      simp only [partialSet, Finset.mem_filter] at hp
      obtain ⟨-, -, -, -, hlt, hle, -⟩ := hp
      constructor <;> intro hx <;> omega
    · intro p hp
      simp only [Finset.mem_coe, partialSet, Finset.mem_filter] at hp
      obtain ⟨-, -, -, -, hlt, hle, -⟩ := hp
      simp only [Finset.mem_coe, Finset.mem_range]
      omega
  rw [hsplit, Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e he
  rw [Finset.mem_range] at he
  have h1 := partialD_mul_le h n l R (e + 1) hn hR (by omega)
  rw [show R + 4 - (e + 1) = R + 3 - e by omega] at h1
  have h2 : ((partialD h l (e + 1)).card : ℚ) * 2 ^ (R + 3 - e) ≤ (bSet h n).card := by
    exact_mod_cast h1
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  exact h2

/-- The partial case summed over `l` and `d`: `≤ (14329/16384) b_h(n)`. -/
theorem partial_sum (h n : ℕ) (hn : 19 ≤ n) :
    ((partialSet h (n - 19)).card + (partialSet h (n - 18)).card +
      (partialSet h (n - 17)).card : ℚ) ≤ 14329 / 16384 * (bSet h n).card := by
  have p1 := partial_card_le h n (n - 19) 11 (by omega) (by norm_num) le_rfl
  have p2 := partial_card_le h n (n - 18) 10 (by omega) (by norm_num) (by norm_num)
  have p3 := partial_card_le h n (n - 17) 9 (by omega) (by norm_num) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at p1 p2 p3
  norm_num at p1 p2 p3
  linarith

/-! ## Combined -/

/-- All covered cases together: `≤ (41759/588111 + 14329/16384) b_h(n)`. -/
theorem combined (h n : ℕ) (hn : 19 ≤ n) :
    ((complete h (n - 19)).card + (complete h (n - 18)).card + (complete h (n - 17)).card +
      ((partialSet h (n - 19)).card + (partialSet h (n - 18)).card +
        (partialSet h (n - 17)).card) : ℚ)
      ≤ (41759 / 588111 + 14329 / 16384) * (bSet h n).card := by
  have := complete_sum h n hn
  have := partial_sum h n hn
  linarith

theorem combined_le (h n : ℕ) (hn : 19 ≤ n) :
    ((complete h (n - 19)).card + (complete h (n - 18)).card + (complete h (n - 17)).card +
      ((partialSet h (n - 19)).card + (partialSet h (n - 18)).card +
        (partialSet h (n - 17)).card) : ℚ) ≤ 19 / 20 * (bSet h n).card := by
  have := combined h n hn
  have hB : (0 : ℚ) ≤ (bSet h n).card := by positivity
  linarith

theorem combined_lt (h n : ℕ) (hn : 19 ≤ n) (hB : 0 < (bSet h n).card) :
    ((complete h (n - 19)).card + (complete h (n - 18)).card + (complete h (n - 17)).card +
      ((partialSet h (n - 19)).card + (partialSet h (n - 18)).card +
        (partialSet h (n - 17)).card) : ℚ) < 19 / 20 * (bSet h n).card := by
  have := combined h n hn
  have hB' : (0 : ℚ) < (bSet h n).card := by exact_mod_cast hB
  linarith

/-! ## The unconditioned long envelope exceeds `2^⌊(h-27)/3⌋ b_h(n)` -/

open Classical in
/-- `F_m` of n-898952959c: all prefix ratios `≥ 1 - 2^-20`, terminal ratio
`≥ 9Kε₋(2/3)^21`. -/
noncomputable def Fset (m : ℕ) : Finset (List Bool) :=
  (words m).filter (fun w => (∀ i ≤ m, 1 - 1 / 2 ^ 20 ≤ ratio (w.take i)) ∧
    9 * K * em * (2 / 3) ^ 21 ≤ ratio w)

/-- Safe triples `11b`. -/
def tris : List Bool → List Bool
  | [] => []
  | b :: c => true :: true :: b :: tris c

theorem length_tris : ∀ c : List Bool, (tris c).length = 3 * c.length
  | [] => rfl
  | b :: c => by simp only [tris, List.length_cons, length_tris c]; ring

theorem tris_inj : ∀ {c c' : List Bool}, tris c = tris c' → c = c'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [tris] at h
  | _ :: _, [], h => by simp [tris] at h
  | b :: c, b' :: c', h => by
      simp only [tris, List.cons.injEq, true_and] at h
      rw [h.1, tris_inj h.2]

theorem one_le_ratio_take_tris : ∀ (c : List Bool) (k : ℕ), 1 ≤ ratio ((tris c).take k)
  | [], k => by simp [tris, ratio]
  | b :: c, 0 => by simp [ratio]
  | b :: c, 1 => by norm_num [tris, ratio]
  | b :: c, 2 => by norm_num [tris, ratio]
  | b :: c, k + 3 => by
      have ih := one_le_ratio_take_tris c k
      have e : (tris (b :: c)).take (k + 3) = [true, true, b] ++ (tris c).take k := by
        simp [tris]
      rw [e, ratio_append]
      have hb : 1 ≤ ratio [true, true, b] := by cases b <;> norm_num [ratio]
      exact one_le_mul_of_one_le_of_one_le hb ih

theorem one_le_ratio_take_rep (m k : ℕ) : 1 ≤ ratio ((List.replicate m true).take k) := by
  rw [List.take_replicate, ratio_replicate]
  exact one_le_pow₀ (by norm_num)

theorem one_le_ratio_take_P (i : ℕ) : 1 ≤ ratio (P.take i) := by
  rcases (show i ≤ 6 ∨ 6 ≤ i by omega) with hi | hi
  · interval_cases i <;> norm_num [P, ratio]
  · rw [List.take_of_length_le (by simp [P]; omega)]
    norm_num [P, ratio]

theorem goodTail_take {s : List Bool} (hs : goodTail s) (k : ℕ) :
    (1 : ℚ) / 2 ≤ ratio (s.take k) := by
  by_cases hk : k ≤ s.length
  · exact hs.1 k hk
  · rw [List.take_of_length_le (by omega)]
    linarith [hs.2]

theorem drop_pre (h : ℕ) (s : List Bool) : (pre h ++ s).drop (6 + h) = s := by
  rw [← length_pre h, List.drop_left]

/-- `h - 27` safe letters: `⌊(h-27)/3⌋` triples `11b`, then odds. -/
def safe (h : ℕ) (c : List Bool) : List Bool := tris c ++ List.replicate ((h - 27) % 3) true

/-- The fixed safe-triple injection of n-9dc2b6a336. -/
def env (h : ℕ) (q : List Bool × List Bool) : List Bool :=
  P ++ (safe h q.1 ++ (q.2.drop (6 + h) ++ List.replicate 10 true))

theorem num_env : 9 * K * em * (2 / 3) ^ 21 ≤ 243 / 64 * (16 * (3 / 2) ^ 10) := by
  norm_num [K, em]

/-- For `h ≥ 27`: `2^⌊(h-27)/3⌋ · b_h(n) ≤ |F_{n-19}|`. -/
theorem envelope (h n : ℕ) (hh : 27 ≤ h) :
    2 ^ ((h - 27) / 3) * (bSet h n).card ≤ (Fset (n - 19)).card := by
  rw [← card_words ((h - 27) / 3), ← Finset.card_product]
  have hinj : Set.InjOn (env h)
      ((words ((h - 27) / 3) ×ˢ bSet h n : Finset _) : Set (List Bool × List Bool)) := by
    rintro ⟨c, z⟩ hq ⟨c', z'⟩ hq' he
    rw [Finset.mem_coe, Finset.mem_product] at hq hq'
    simp only [mem_words, bSet, Finset.mem_filter] at hq hq'
    obtain ⟨hc, -, s, rfl, -⟩ := hq
    obtain ⟨hc', -, s', rfl, -⟩ := hq'
    simp only [env, drop_pre] at he
    have he1 := List.append_cancel_left he
    have hlen : (safe h c).length = (safe h c').length := by
      simp [safe, length_tris, hc, hc']
    obtain ⟨hsafe, he2⟩ := List.append_inj he1 hlen
    have hss : s = s' := List.append_cancel_right he2
    have hcc : c = c' := by
      unfold safe at hsafe
      exact tris_inj (List.append_inj hsafe (by simp [length_tris, hc, hc'])).1
    rw [hss, hcc]
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.card_le_card
  intro w hw
  obtain ⟨⟨c, z⟩, hq, rfl⟩ := Finset.mem_image.mp hw
  simp only [Finset.mem_product, mem_words, bSet, Finset.mem_filter] at hq
  obtain ⟨hc, hzl, s, rfl, hs⟩ := hq
  simp only [env, drop_pre]
  have hsl : s.length + 8 + h = n := by
    simp only [List.length_append, length_pre] at hzl
    omega
  have hsafe : (safe h c).length = h - 27 := by
    simp only [safe, List.length_append, length_tris, hc, List.length_replicate]
    omega
  have hPl : P.length = 6 := rfl
  have hu : ∀ k, 1 ≤ ratio ((safe h c).take k) := by
    intro k
    unfold safe
    rw [ratio_take_append]
    exact one_le_mul_of_one_le_of_one_le (one_le_ratio_take_tris c k) (one_le_ratio_take_rep _ _)
  have hP : ratio P = 243 / 64 := by norm_num [P, ratio]
  simp only [Fset, Finset.mem_filter, mem_words]
  refine ⟨?_, fun i _ => ?_, ?_⟩
  · simp only [List.length_append, List.length_replicate, hsafe, hPl]
    omega
  · rw [ratio_take_append, ratio_take_append, ratio_take_append]
    by_cases hi2 : i - P.length - (safe h c).length = 0
    · rw [hi2, List.take_zero, ratio_nil, Nat.zero_sub, List.take_zero, ratio_nil, mul_one,
        mul_one]
      have := one_le_mul_of_one_le_of_one_le (one_le_ratio_take_P i) (hu (i - P.length))
      have : (1 : ℚ) - 1 / 2 ^ 20 ≤ 1 := by norm_num
      linarith
    · rw [List.take_of_length_le (by omega : P.length ≤ i), hP]
      have h1 := hu (i - P.length)
      have h2 := goodTail_take hs (i - P.length - (safe h c).length)
      have h3 := one_le_ratio_take_rep 10 (i - P.length - (safe h c).length - s.length)
      have hy := ratio_pos (s.take (i - P.length - (safe h c).length))
      have hz := ratio_pos ((List.replicate 10 true).take
        (i - P.length - (safe h c).length - s.length))
      have hyz := mul_le_mul_of_nonneg_left h3 hy.le
      have hyz' := mul_le_mul_of_nonneg_right h1 (mul_pos hy hz).le
      nlinarith
  · rw [ratio_append, ratio_append, ratio_append, hP, ratio_replicate]
    have h1 : 1 ≤ ratio (safe h c) := by
      have := hu (safe h c).length
      rwa [List.take_of_length_le le_rfl] at this
    have h2 := hs.2
    have h3 : (16 : ℚ) * (3 / 2) ^ 10 ≤ ratio s * (3 / 2) ^ 10 :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : ratio s * (3 / 2) ^ 10 ≤ ratio (safe h c) * (ratio s * (3 / 2) ^ 10) := by
      have := mul_le_mul_of_nonneg_right h1 (mul_pos (ratio_pos s) (by positivity : (0 : ℚ) < (3 / 2) ^ 10)).le
      linarith
    have := num_env
    nlinarith

end RowZeroPrefixSplice
