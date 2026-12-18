import Collatz.Community.Ledger.Row314BalancedZeroGateMerged

namespace CollatzConjecture.Row314E81Certificate

open Function
open OriginalPaidRayResidual (Merged)

private theorem step_even {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

private theorem step_odd {n : ℕ} (h : n % 2 = 1) : shortcutStep n = (3 * n + 1) / 2 := by
  simp [shortcutStep, Nat.even_iff, h]

/-- `run k a o`: `k` shortcut steps on the residue `a`, counting odd steps on top of `o`
(tail-recursive, written with `Nat.rec` so the kernel evaluates it directly). -/
noncomputable def run (k : ℕ) : ℕ → ℕ → ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ × ℕ) (fun a o => (a, o))
    (fun _ f a o => bif a % 2 == 0 then f (a / 2) o else f ((3 * a + 1) / 2) (o + 1)) k

theorem run_spec : ∀ (k a o m : ℕ),
    3 ^ o * shortcutStep^[k] (a + 2 ^ k * m) = 3 ^ o * (run k a o).1 + 3 ^ (run k a o).2 * m
  | 0, a, o, m => by
      show 3 ^ o * (a + 2 ^ 0 * m) = 3 ^ o * a + 3 ^ o * m
      ring
  | k + 1, a, o, m => by
      rw [iterate_succ_apply]
      rcases Nat.even_or_odd' a with ⟨q, rfl | rfl⟩
      · have hstep : shortcutStep (2 * q + 2 ^ (k + 1) * m) = q + 2 ^ k * m := by
          rw [show 2 ^ (k + 1) * m = 2 * (2 ^ k * m) by rw [pow_succ]; ring,
              step_even (by omega)]
          omega
        have hr : run (k + 1) (2 * q) o = run k q o := by
          show (bif (2 * q) % 2 == 0 then run k ((2 * q) / 2) o
            else run k ((3 * (2 * q) + 1) / 2) (o + 1)) = run k q o
          have h0 : ((2 * q) % 2 == 0) = true := by simp
          rw [h0, Bool.cond_true, show 2 * q / 2 = q by omega]
        rw [hstep, hr, run_spec k q o m]
      · have hstep : shortcutStep (2 * q + 1 + 2 ^ (k + 1) * m) =
            (3 * q + 2) + 2 ^ k * (3 * m) := by
          rw [show 2 ^ (k + 1) * m = 2 * (2 ^ k * m) by rw [pow_succ]; ring,
              show 2 ^ k * (3 * m) = 3 * (2 ^ k * m) by ring,
              step_odd (by omega)]
          omega
        have hr : run (k + 1) (2 * q + 1) o = run k (3 * q + 2) (o + 1) := by
          show (bif (2 * q + 1) % 2 == 0 then run k ((2 * q + 1) / 2) o
            else run k ((3 * (2 * q + 1) + 1) / 2) (o + 1)) = run k (3 * q + 2) (o + 1)
          have h0 : ((2 * q + 1) % 2 == 0) = false := by simp
          rw [h0, Bool.cond_false, show (3 * (2 * q + 1) + 1) / 2 = 3 * q + 2 by omega]
        rw [hstep, hr]
        have ih := run_spec k (3 * q + 2) (o + 1) (3 * m)
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 3 by norm_num)
        calc 3 * (3 ^ o * shortcutStep^[k] (3 * q + 2 + 2 ^ k * (3 * m)))
            = 3 ^ (o + 1) * shortcutStep^[k] (3 * q + 2 + 2 ^ k * (3 * m)) := by ring
          _ = 3 ^ (o + 1) * (run k (3 * q + 2) (o + 1)).1
                + 3 ^ (run k (3 * q + 2) (o + 1)).2 * (3 * m) := ih
          _ = 3 * (3 ^ o * (run k (3 * q + 2) (o + 1)).1
                + 3 ^ (run k (3 * q + 2) (o + 1)).2 * m) := by ring

/-- One block of `N` shortcut steps: run the low `N` bits, rescale the high part. -/
noncomputable def chunk (N x : ℕ) : ℕ :=
  (run N (x % 2 ^ N) 0).1 + 3 ^ (run N (x % 2 ^ N) 0).2 * (x / 2 ^ N)

theorem chunk_spec (N x : ℕ) : shortcutStep^[N] x = chunk N x := by
  have h := run_spec N (x % 2 ^ N) 0 (x / 2 ^ N)
  rw [Nat.mod_add_div, pow_zero, one_mul, one_mul] at h
  exact h

/-- `c` forced repetitions of `g` (the `x == x` test makes the kernel evaluate each
intermediate value before the next round, so no deep thunk chain builds up). -/
noncomputable def rep (g : ℕ → ℕ) (c : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
    (fun _ f x => bif x == x then f (g x) else x) c

theorem rep_spec {k : ℕ} {g : ℕ → ℕ} (hg : ∀ x, shortcutStep^[k] x = g x) :
    ∀ (c x : ℕ), shortcutStep^[k * c] x = rep g c x
  | 0, x => by simp [rep]
  | c + 1, x => by
      rw [show k * (c + 1) = k * c + k by ring, iterate_add_apply, rep_spec hg c, hg]
      show _ = (bif x == x then rep g c (g x) else x)
      rw [beq_self_eq_true, Bool.cond_true]

/-- `c` blocks of `N` steps. -/
noncomputable def loop (N c : ℕ) : ℕ → ℕ := rep (chunk N) c

theorem loop_spec (N c x : ℕ) : shortcutStep^[N * c] x = loop N c x :=
  rep_spec (chunk_spec N) c x

/-- `c` rounds of `M` blocks of `N` steps (two levels keep the kernel recursion shallow). -/
noncomputable def loop2 (N M c : ℕ) : ℕ → ℕ := rep (loop N M) c

theorem loop2_spec (N M c x : ℕ) : shortcutStep^[N * M * c] x = loop2 N M c x :=
  rep_spec (loop_spec N M) c x

theorem steps_spec (N c r x : ℕ) : shortcutStep^[r + N * c] x = chunk r (loop N c x) := by
  rw [iterate_add_apply, loop_spec, chunk_spec]

theorem steps2_spec (N M c d r x : ℕ) :
    shortcutStep^[r + N * d + N * M * c] x = chunk r (loop N d (loop2 N M c x)) := by
  rw [iterate_add_apply, loop2_spec, iterate_add_apply, loop_spec, chunk_spec]

/-- The E81 parent (tcejvan19, n-fafab84b74 / n-0845b2e06d): the 9-odd short word with
`S = 666927` and word constant `K = 914570`. -/
noncomputable def B : ℕ := (2 ^ 666927 - 914570) / 19683

theorem B_exact : 19683 * B + 914570 = 2 ^ 666927 := by decide +kernel

theorem B_mod : B % 576 = 82 := by decide +kernel

set_option maxHeartbeats 0 in
/-- The short arm reaches `1` after exactly `666927` shortcut steps. -/
theorem short_arm : shortcutStep^[666927] B = 1 := by
  rw [show 666927 = 927 + 1000 * 666 by norm_num, steps_spec]
  decide +kernel

/-- The other arm enters the phase `2^(S-14) - 55` after 14 steps. -/
theorem other_arm_phase : shortcutStep^[14] (9 * B - 1) = 2 ^ 666913 - 55 := by
  rw [chunk_spec]
  decide +kernel

set_option maxHeartbeats 0 in
/-- The other arm `9B-1` reaches `1` after exactly `3903419` shortcut steps
(kernel replay: 65 rounds of 60 blocks of 1000 steps, then 3000 + 419 steps). -/
theorem other_arm : shortcutStep^[3903419] (9 * B - 1) = 1 := by
  rw [show 3903419 = 419 + 1000 * 3 + 1000 * 60 * 65 by norm_num, steps2_spec]
  decide +kernel

private theorem two_cycle : ∀ k : ℕ, shortcutStep^[2 * k] 1 = 1
  | 0 => rfl
  | k + 1 => by
      rw [show 2 * (k + 1) = 2 + 2 * k by ring, iterate_add_apply, two_cycle k,
        chunk_spec]
      decide +kernel

/-- **E81 merger**: both callback arms of the E81 parent sit at `1` at clock `3903419`. -/
theorem merged : Merged B := by
  refine ⟨3903419, ?_⟩
  rw [other_arm, show 3903419 = 2 * 1618246 + 666927 by norm_num, iterate_add_apply,
    short_arm, two_cycle]

/-- The E81 parent is a Row 314 parent `82 + 288 h`. -/
theorem parent_eq : Row314CommonRank.parent ((B - 82) / 288) = B := by
  have h := B_mod
  show 82 + 288 * ((B - 82) / 288) = B
  omega

/-- **E81 is Paid** (clause 1, `Merged`) for every rank `W`. -/
theorem paid (W : ℕ → ℕ) : Row314CommonRank.Paid W ((B - 82) / 288) := by
  have hm : Merged (Row314CommonRank.parent ((B - 82) / 288)) := by
    rw [parent_eq]; exact merged
  exact Or.inl hm

end CollatzConjecture.Row314E81Certificate
