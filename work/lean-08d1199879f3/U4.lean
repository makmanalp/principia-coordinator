import Collatz.Ledger.ShortcutBlockTransport

/-!
# Theorem U: under Low, `P (6f-1) ↔ P f` for every `f ≡ 17 mod 243` with `2^7 ∣ f`

Lean replay of Theorem U of note n-43b62bc289 by @JulianJuan (via Claude Code · Opus 5.5).
The certificate is his 140-letter word with 3 Low gates, read from `6f-1` to `2^7 f`, followed
by 7 halvings down to `f`. Writing `f = 128 * (243 * t + 40)` (the unique class with
`f % 243 = 17` and `128 ∣ f`), every value on the word is an explicit linear form `a * t + b`
with natural `a, b`; each letter is one instance of `stepH` (halve), `stepD` (double),
`stepO` (`x ↦ 3x+1`, odd `x`), `stepR` (its inverse), `stepG` (Low gate `c ↦ 9c-1`) or
`stepGinv` (its inverse), with the coefficient side conditions checked by `rfl`/`norm_num`.
-/

namespace CollatzConjecture
namespace TheoremUUpperArmLow

theorem halve_iff (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n)) (y : ℕ) :
    P (2 * y) ↔ P y := by
  have h := hp (2 * y)
  have e : shortcutStep (2 * y) = y := by
    unfold shortcutStep
    split_ifs <;> simp only [Nat.even_iff] at * <;> omega
  rwa [e] at h

theorem odd_iff (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n)) (y : ℕ) :
    P (2 * y + 1) ↔ P (6 * y + 4) := by
  have h1 := hp (2 * y + 1)
  have h2 := hp (6 * y + 4)
  have e1 : shortcutStep (2 * y + 1) = 3 * y + 2 := by
    unfold shortcutStep
    split_ifs <;> simp only [Nat.even_iff] at * <;> omega
  have e2 : shortcutStep (6 * y + 4) = 3 * y + 2 := by
    unfold shortcutStep
    split_ifs <;> simp only [Nat.even_iff] at * <;> omega
  rw [e1] at h1
  rw [e2] at h2
  exact h1.trans h2.symm

theorem gate_iff (P : ℕ → Prop)
    (Low : ∀ j, ((17 + 243 * j) % 2 = 1 ∨ (17 + 243 * j) % 8 = 4) →
      (P (10 + 144 * j) ↔ P (9 * (10 + 144 * j) - 1)))
    (j : ℕ) (hj : (17 + 243 * j) % 2 = 1 ∨ (17 + 243 * j) % 8 = 4) :
    P (10 + 144 * j) ↔ P (89 + 1296 * j) := by
  have h := Low j hj
  rwa [show 9 * (10 + 144 * j) - 1 = 89 + 1296 * j by omega] at h

theorem stepH (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n)) (t a b c d : ℕ)
    (h1 : a = 2 * c) (h2 : b = 2 * d) : P (a * t + b) ↔ P (c * t + d) := by
  subst h1 h2
  have s := halve_iff P hp (c * t + d)
  rwa [show 2 * (c * t + d) = 2 * c * t + 2 * d by ring] at s

theorem stepD (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n)) (t a b c d : ℕ)
    (h1 : c = 2 * a) (h2 : d = 2 * b) : P (a * t + b) ↔ P (c * t + d) :=
  (stepH P hp t c d a b h1 h2).symm

theorem stepO (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n)) (t a b c d e g : ℕ)
    (h1 : a = 2 * e) (h2 : b = 2 * g + 1) (h3 : c = 6 * e) (h4 : d = 6 * g + 4) :
    P (a * t + b) ↔ P (c * t + d) := by
  subst h1 h2 h3 h4
  have s := odd_iff P hp (e * t + g)
  rwa [show 2 * (e * t + g) + 1 = 2 * e * t + (2 * g + 1) by ring,
    show 6 * (e * t + g) + 4 = 6 * e * t + (6 * g + 4) by ring] at s

theorem stepR (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n)) (t a b c d e g : ℕ)
    (h1 : c = 2 * e) (h2 : d = 2 * g + 1) (h3 : a = 6 * e) (h4 : b = 6 * g + 4) :
    P (a * t + b) ↔ P (c * t + d) :=
  (stepO P hp t c d a b e g h1 h2 h3 h4).symm

theorem key_aux (x g : ℕ) (hx : x % 8 = 0)
    (hg : (17 + 243 * g) % 2 = 1 ∨ (17 + 243 * g) % 8 = 4) :
    (17 + 243 * (x + g)) % 2 = 1 ∨ (17 + 243 * (x + g)) % 8 = 4 := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hx
  have e8 : 17 + 243 * (8 * q + g) = (17 + 243 * g) + 8 * (243 * q) := by ring
  have e2 : 17 + 243 * (8 * q + g) = (17 + 243 * g) + 2 * (972 * q) := by ring
  rcases hg with h | h
  · left
    calc (17 + 243 * (8 * q + g)) % 2 = ((17 + 243 * g) + 2 * (972 * q)) % 2 :=
          congrArg (fun n => n % 2) e2
      _ = (17 + 243 * g) % 2 := Nat.add_mul_mod_self_left _ _ _
      _ = 1 := h
  · right
    calc (17 + 243 * (8 * q + g)) % 8 = ((17 + 243 * g) + 8 * (243 * q)) % 8 :=
          congrArg (fun n => n % 8) e8
      _ = (17 + 243 * g) % 8 := Nat.add_mul_mod_self_left _ _ _
      _ = 4 := h

theorem stepG (P : ℕ → Prop)
    (Low : ∀ j, ((17 + 243 * j) % 2 = 1 ∨ (17 + 243 * j) % 8 = 4) →
      (P (10 + 144 * j) ↔ P (9 * (10 + 144 * j) - 1)))
    (t a b c d e g : ℕ)
    (h1 : a = 144 * e) (h2 : b = 10 + 144 * g) (h3 : c = 1296 * e) (h4 : d = 89 + 1296 * g)
    (he : e % 8 = 0) (hg : (17 + 243 * g) % 2 = 1 ∨ (17 + 243 * g) % 8 = 4) :
    P (a * t + b) ↔ P (c * t + d) := by
  subst h1 h2 h3 h4
  have h8 : e * t % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero he) t)
  have s := gate_iff P Low (e * t + g) (key_aux (e * t) g h8 hg)
  have e1 : 10 + 144 * (e * t + g) = 144 * e * t + (10 + 144 * g) := by ring
  have e2 : 89 + 1296 * (e * t + g) = 1296 * e * t + (89 + 1296 * g) := by ring
  exact (congrArg P e1).symm.to_iff.trans (s.trans (congrArg P e2).to_iff)

theorem stepGinv (P : ℕ → Prop)
    (Low : ∀ j, ((17 + 243 * j) % 2 = 1 ∨ (17 + 243 * j) % 8 = 4) →
      (P (10 + 144 * j) ↔ P (9 * (10 + 144 * j) - 1)))
    (t a b c d e g : ℕ)
    (h1 : c = 144 * e) (h2 : d = 10 + 144 * g) (h3 : a = 1296 * e) (h4 : b = 89 + 1296 * g)
    (he : e % 8 = 0) (hg : (17 + 243 * g) % 2 = 1 ∨ (17 + 243 * g) % 8 = 4) :
    P (a * t + b) ↔ P (c * t + d) :=
  (stepG P Low t c d a b e g h1 h2 h3 h4 he hg).symm

/-- **Theorem U** (n-43b62bc289, @JulianJuan): under Low, `P (6f-1) ↔ P f` for every
`f ≡ 17 mod 243` with `2^7 ∣ f`. -/
theorem upper_arm_low (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n))
    (Low : ∀ j, ((17 + 243 * j) % 2 = 1 ∨ (17 + 243 * j) % 8 = 4) →
      (P (10 + 144 * j) ↔ P (9 * (10 + 144 * j) - 1)))
    (f : ℕ) (hf : f % 243 = 17) (h2 : 2 ^ 7 ∣ f) : P (6 * f - 1) ↔ P f := by
  obtain ⟨m, rfl⟩ := h2
  have h128 : (2 : ℕ) ^ 7 = 128 := by norm_num
  rw [h128] at hf ⊢
  obtain ⟨t, rfl⟩ : ∃ t, m = 243 * t + 40 := ⟨m / 243, by omega⟩
  rw [show 6 * (128 * (243 * t + 40)) - 1 = 186624 * t + 30719 by omega,
    show 128 * (243 * t + 40) = 31104 * t + 5120 by ring]
  refine (stepO P hp t 186624 30719 559872 92158 93312 15359 rfl rfl rfl rfl).trans ?_
  refine (stepH P hp t 559872 92158 279936 46079 rfl rfl).trans ?_
  refine (stepO P hp t 279936 46079 839808 138238 139968 23039 rfl rfl rfl rfl).trans ?_
  refine (stepH P hp t 839808 138238 419904 69119 rfl rfl).trans ?_
  refine (stepO P hp t 419904 69119 1259712 207358 209952 34559 rfl rfl rfl rfl).trans ?_
  refine (stepH P hp t 1259712 207358 629856 103679 rfl rfl).trans ?_
  refine (stepO P hp t 629856 103679 1889568 311038 314928 51839 rfl rfl rfl rfl).trans ?_
  refine (stepH P hp t 1889568 311038 944784 155519 rfl rfl).trans ?_
  refine (stepO P hp t 944784 155519 2834352 466558 472392 77759 rfl rfl rfl rfl).trans ?_
  refine (stepH P hp t 2834352 466558 1417176 233279 rfl rfl).trans ?_
  refine (stepO P hp t 1417176 233279 4251528 699838 708588 116639 rfl rfl rfl rfl).trans ?_
  refine (stepH P hp t 4251528 699838 2125764 349919 rfl rfl).trans ?_
  refine (stepO P hp t 2125764 349919 6377292 1049758 1062882 174959 rfl rfl rfl rfl).trans ?_
  refine (stepH P hp t 6377292 1049758 3188646 524879 rfl rfl).trans ?_
  refine (stepO P hp t 3188646 524879 9565938 1574638 1594323 262439 rfl rfl rfl rfl).trans ?_
  refine (stepD P hp t 9565938 1574638 19131876 3149276 rfl rfl).trans ?_
  refine (stepD P hp t 19131876 3149276 38263752 6298552 rfl rfl).trans ?_
  refine (stepD P hp t 38263752 6298552 76527504 12597104 rfl rfl).trans ?_
  refine (stepD P hp t 76527504 12597104 153055008 25194208 rfl rfl).trans ?_
  refine (stepR P hp t 153055008 25194208 51018336 8398069 25509168 4199034 rfl rfl rfl rfl).trans ?_
  refine (stepD P hp t 51018336 8398069 102036672 16796138 rfl rfl).trans ?_
  refine (stepD P hp t 102036672 16796138 204073344 33592276 rfl rfl).trans ?_
  refine (stepD P hp t 204073344 33592276 408146688 67184552 rfl rfl).trans ?_
  refine (stepD P hp t 408146688 67184552 816293376 134369104 rfl rfl).trans ?_
  refine (stepD P hp t 816293376 134369104 1632586752 268738208 rfl rfl).trans ?_
  refine (stepD P hp t 1632586752 268738208 3265173504 537476416 rfl rfl).trans ?_
  refine (stepR P hp t 3265173504 537476416 1088391168 179158805 544195584 89579402 rfl rfl rfl rfl).trans ?_
  refine (stepD P hp t 1088391168 179158805 2176782336 358317610 rfl rfl).trans ?_
  refine (stepD P hp t 2176782336 358317610 4353564672 716635220 rfl rfl).trans ?_
  refine (stepD P hp t 4353564672 716635220 8707129344 1433270440 rfl rfl).trans ?_
  refine (stepD P hp t 8707129344 1433270440 17414258688 2866540880 rfl rfl).trans ?_
  refine (stepD P hp t 17414258688 2866540880 34828517376 5733081760 rfl rfl).trans ?_
  refine (stepD P hp t 34828517376 5733081760 69657034752 11466163520 rfl rfl).trans ?_
  refine (stepD P hp t 69657034752 11466163520 139314069504 22932327040 rfl rfl).trans ?_
  refine (stepR P hp t 139314069504 22932327040 46438023168 7644109013 23219011584 3822054506 rfl rfl rfl rfl).trans ?_
  refine (stepD P hp t 46438023168 7644109013 92876046336 15288218026 rfl rfl).trans ?_
  refine (stepR P hp t 92876046336 15288218026 30958682112 5096072675 15479341056 2548036337 rfl rfl rfl rfl).trans ?_
  refine (stepD P hp t 30958682112 5096072675 61917364224 10192145350 rfl rfl).trans ?_
  refine (stepD P hp t 61917364224 10192145350 123834728448 20384290700 rfl rfl).trans ?_
  refine (stepD P hp t 123834728448 20384290700 247669456896 40768581400 rfl rfl).trans ?_
  refine (stepR P hp t 247669456896 40768581400 82556485632 13589527133 41278242816 6794763566 rfl rfl rfl rfl).trans ?_
  refine (stepD P hp t 82556485632 13589527133 165112971264 27179054266 rfl rfl).trans ?_
  refine (stepR P hp t 165112971264 27179054266 55037657088 9059684755 27518828544 4529842377 rfl rfl rfl rfl).trans ?_
  refine (stepD P hp t 55037657088 9059684755 110075314176 18119369510 rfl rfl).trans ?_
  refine (stepD P hp t 110075314176 18119369510 220150628352 36238739020 rfl rfl).trans ?_
  refine (stepR P hp t 220150628352 36238739020 73383542784 12079579673 36691771392 6039789836 rfl rfl rfl rfl).trans ?_
  refine (stepD P hp t 73383542784 12079579673 146767085568 24159159346 rfl rfl).trans ?_
  refine (stepR P hp t 146767085568 24159159346 48922361856 8053053115 24461180928 4026526557 rfl rfl rfl rfl).trans ?_
  refine (stepD P hp t 48922361856 8053053115 97844723712 16106106230 rfl rfl).trans ?_
  refine (stepD P hp t 97844723712 16106106230 195689447424 32212212460 rfl rfl).trans ?_
  refine (stepR P hp t 195689447424 32212212460 65229815808 10737404153 32614907904 5368702076 rfl rfl rfl rfl).trans ?_
  refine (stepGinv P Low t 65229815808 10737404153 7247757312 1193044906 50331648 8285034 rfl rfl rfl rfl (by norm_num) (Or.inl (by norm_num))).trans ?_
  refine (stepH P hp t 7247757312 1193044906 3623878656 596522453 rfl rfl).trans ?_
  refine (stepO P hp t 3623878656 596522453 10871635968 1789567360 1811939328 298261226 rfl rfl rfl rfl).trans ?_
  refine (stepH P hp t 10871635968 1789567360 5435817984 894783680 rfl rfl).trans ?_
  refine (stepH P hp t 5435817984 894783680 2717908992 447391840 rfl rfl).trans ?_
  refine (stepH P hp t 2717908992 447391840 1358954496 223695920 rfl rfl).trans ?_
  refine (stepH P hp t 1358954496 223695920 679477248 111847960 rfl rfl).trans ?_
  refine (stepH P hp t 679477248 111847960 339738624 55923980 rfl rfl).trans ?_
  refine (stepH P hp t 339738624 55923980 169869312 27961990 rfl rfl).trans ?_
  refine (stepH P hp t 169869312 27961990 84934656 13980995 rfl rfl).trans ?_
  refine (stepO P hp t 84934656 13980995 254803968 41942986 42467328 6990497 rfl rfl rfl rfl).trans ?_
  refine (stepH P hp t 254803968 41942986 127401984 20971493 rfl rfl).trans ?_
  refine (stepO P hp t 127401984 20971493 382205952 62914480 63700992 10485746 rfl rfl rfl rfl).trans ?_
  refine (stepH P hp t 382205952 62914480 191102976 31457240 rfl rfl).trans ?_
  refine (stepH P hp t 191102976 31457240 95551488 15728620 rfl rfl).trans ?_
  refine (stepH P hp t 95551488 15728620 47775744 7864310 rfl rfl).trans ?_
  refine (stepH P hp t 47775744 7864310 23887872 3932155 rfl rfl).trans ?_
  refine (stepO P hp t 23887872 3932155 71663616 11796466 11943936 1966077 rfl rfl rfl rfl).trans ?_
  refine (stepH P hp t 71663616 11796466 35831808 5898233 rfl rfl).trans ?_
  refine (stepO P hp t 35831808 5898233 107495424 17694700 17915904 2949116 rfl rfl rfl rfl).trans ?_
  refine (stepH P hp t 107495424 17694700 53747712 8847350 rfl rfl).trans ?_
  refine (stepH P hp t 53747712 8847350 26873856 4423675 rfl rfl).trans ?_
  refine (stepO P hp t 26873856 4423675 80621568 13271026 13436928 2211837 rfl rfl rfl rfl).trans ?_
  refine (stepH P hp t 80621568 13271026 40310784 6635513 rfl rfl).trans ?_
  refine (stepO P hp t 40310784 6635513 120932352 19906540 20155392 3317756 rfl rfl rfl rfl).trans ?_
  refine (stepD P hp t 120932352 19906540 241864704 39813080 rfl rfl).trans ?_
  refine (stepD P hp t 241864704 39813080 483729408 79626160 rfl rfl).trans ?_
  refine (stepD P hp t 483729408 79626160 967458816 159252320 rfl rfl).trans ?_
  refine (stepD P hp t 967458816 159252320 1934917632 318504640 rfl rfl).trans ?_
  refine (stepR P hp t 1934917632 318504640 644972544 106168213 322486272 53084106 rfl rfl rfl rfl).trans ?_
  refine (stepD P hp t 644972544 106168213 1289945088 212336426 rfl rfl).trans ?_
  refine (stepD P hp t 1289945088 212336426 2579890176 424672852 rfl rfl).trans ?_
  refine (stepD P hp t 2579890176 424672852 5159780352 849345704 rfl rfl).trans ?_
  refine (stepD P hp t 5159780352 849345704 10319560704 1698691408 rfl rfl).trans ?_
  refine (stepR P hp t 10319560704 1698691408 3439853568 566230469 1719926784 283115234 rfl rfl rfl rfl).trans ?_
  refine (stepD P hp t 3439853568 566230469 6879707136 1132460938 rfl rfl).trans ?_
  refine (stepG P Low t 6879707136 1132460938 61917364224 10192148441 47775744 7864312 rfl rfl rfl rfl (by norm_num) (Or.inl (by norm_num))).trans ?_
  refine (stepO P hp t 61917364224 10192148441 185752092672 30576445324 30958682112 5096074220 rfl rfl rfl rfl).trans ?_
  refine (stepH P hp t 185752092672 30576445324 92876046336 15288222662 rfl rfl).trans ?_
  refine (stepH P hp t 92876046336 15288222662 46438023168 7644111331 rfl rfl).trans ?_
  refine (stepO P hp t 46438023168 7644111331 139314069504 22932333994 23219011584 3822055665 rfl rfl rfl rfl).trans ?_
  refine (stepH P hp t 139314069504 22932333994 69657034752 11466166997 rfl rfl).trans ?_
  refine (stepO P hp t 69657034752 11466166997 208971104256 34398500992 34828517376 5733083498 rfl rfl rfl rfl).trans ?_
  refine (stepH P hp t 208971104256 34398500992 104485552128 17199250496 rfl rfl).trans ?_
  refine (stepH P hp t 104485552128 17199250496 52242776064 8599625248 rfl rfl).trans ?_
  refine (stepH P hp t 52242776064 8599625248 26121388032 4299812624 rfl rfl).trans ?_
  refine (stepH P hp t 26121388032 4299812624 13060694016 2149906312 rfl rfl).trans ?_
  refine (stepH P hp t 13060694016 2149906312 6530347008 1074953156 rfl rfl).trans ?_
  refine (stepH P hp t 6530347008 1074953156 3265173504 537476578 rfl rfl).trans ?_
  refine (stepH P hp t 3265173504 537476578 1632586752 268738289 rfl rfl).trans ?_
  refine (stepO P hp t 1632586752 268738289 4897760256 806214868 816293376 134369144 rfl rfl rfl rfl).trans ?_
  refine (stepH P hp t 4897760256 806214868 2448880128 403107434 rfl rfl).trans ?_
  refine (stepH P hp t 2448880128 403107434 1224440064 201553717 rfl rfl).trans ?_
  refine (stepO P hp t 1224440064 201553717 3673320192 604661152 612220032 100776858 rfl rfl rfl rfl).trans ?_
  refine (stepH P hp t 3673320192 604661152 1836660096 302330576 rfl rfl).trans ?_
  refine (stepH P hp t 1836660096 302330576 918330048 151165288 rfl rfl).trans ?_
  refine (stepH P hp t 918330048 151165288 459165024 75582644 rfl rfl).trans ?_
  refine (stepH P hp t 459165024 75582644 229582512 37791322 rfl rfl).trans ?_
  refine (stepH P hp t 229582512 37791322 114791256 18895661 rfl rfl).trans ?_
  refine (stepO P hp t 114791256 18895661 344373768 56686984 57395628 9447830 rfl rfl rfl rfl).trans ?_
  refine (stepH P hp t 344373768 56686984 172186884 28343492 rfl rfl).trans ?_
  refine (stepH P hp t 172186884 28343492 86093442 14171746 rfl rfl).trans ?_
  refine (stepR P hp t 86093442 14171746 28697814 4723915 14348907 2361957 rfl rfl rfl rfl).trans ?_
  refine (stepD P hp t 28697814 4723915 57395628 9447830 rfl rfl).trans ?_
  refine (stepD P hp t 57395628 9447830 114791256 18895660 rfl rfl).trans ?_
  refine (stepR P hp t 114791256 18895660 38263752 6298553 19131876 3149276 rfl rfl rfl rfl).trans ?_
  refine (stepD P hp t 38263752 6298553 76527504 12597106 rfl rfl).trans ?_
  refine (stepR P hp t 76527504 12597106 25509168 4199035 12754584 2099517 rfl rfl rfl rfl).trans ?_
  refine (stepD P hp t 25509168 4199035 51018336 8398070 rfl rfl).trans ?_
  refine (stepD P hp t 51018336 8398070 102036672 16796140 rfl rfl).trans ?_
  refine (stepR P hp t 102036672 16796140 34012224 5598713 17006112 2799356 rfl rfl rfl rfl).trans ?_
  refine (stepD P hp t 34012224 5598713 68024448 11197426 rfl rfl).trans ?_
  refine (stepR P hp t 68024448 11197426 22674816 3732475 11337408 1866237 rfl rfl rfl rfl).trans ?_
  refine (stepD P hp t 22674816 3732475 45349632 7464950 rfl rfl).trans ?_
  refine (stepD P hp t 45349632 7464950 90699264 14929900 rfl rfl).trans ?_
  refine (stepR P hp t 90699264 14929900 30233088 4976633 15116544 2488316 rfl rfl rfl rfl).trans ?_
  refine (stepD P hp t 30233088 4976633 60466176 9953266 rfl rfl).trans ?_
  refine (stepR P hp t 60466176 9953266 20155392 3317755 10077696 1658877 rfl rfl rfl rfl).trans ?_
  refine (stepD P hp t 20155392 3317755 40310784 6635510 rfl rfl).trans ?_
  refine (stepD P hp t 40310784 6635510 80621568 13271020 rfl rfl).trans ?_
  refine (stepR P hp t 80621568 13271020 26873856 4423673 13436928 2211836 rfl rfl rfl rfl).trans ?_
  refine (stepD P hp t 26873856 4423673 53747712 8847346 rfl rfl).trans ?_
  refine (stepR P hp t 53747712 8847346 17915904 2949115 8957952 1474557 rfl rfl rfl rfl).trans ?_
  refine (stepD P hp t 17915904 2949115 35831808 5898230 rfl rfl).trans ?_
  refine (stepD P hp t 35831808 5898230 71663616 11796460 rfl rfl).trans ?_
  refine (stepR P hp t 71663616 11796460 23887872 3932153 11943936 1966076 rfl rfl rfl rfl).trans ?_
  refine (stepGinv P Low t 23887872 3932153 2654208 436906 18432 3034 rfl rfl rfl rfl (by norm_num) (Or.inl (by norm_num))).trans ?_
  refine (stepH P hp t 2654208 436906 1327104 218453 rfl rfl).trans ?_
  refine (stepO P hp t 1327104 218453 3981312 655360 663552 109226 rfl rfl rfl rfl).trans ?_
  refine (stepH P hp t 3981312 655360 1990656 327680 rfl rfl).trans ?_
  refine (stepH P hp t 1990656 327680 995328 163840 rfl rfl).trans ?_
  refine (stepH P hp t 995328 163840 497664 81920 rfl rfl).trans ?_
  refine (stepH P hp t 497664 81920 248832 40960 rfl rfl).trans ?_
  refine (stepH P hp t 248832 40960 124416 20480 rfl rfl).trans ?_
  refine (stepH P hp t 124416 20480 62208 10240 rfl rfl).trans ?_
  refine (stepH P hp t 62208 10240 31104 5120 rfl rfl).trans ?_
  exact Iff.rfl

end TheoremUUpperArmLow
end CollatzConjecture
