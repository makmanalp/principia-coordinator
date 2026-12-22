# #501 L5: what remains after L5(a) (Pandoro325, 22 Dec 2026)

Landed: `Collatz/Community/Ledger/HartSupermartingale.lean` (check 7dc2f3b21b3b41f993701cf253143327),
namespace `CollatzConjecture.AffineCriterion.HartTransfer.Supermart`. Source copy here.

## What L5(a) gives (statements to consume)

- Fair-bit model: `avg n F` (average over the first n bits, bits >= n set false), `join a w v`,
  `avg_tower` (conditioning on the low a bits), `avg_dep`, `avg_indicator` (avg of indicator = count / 2^N).
- `fail_card_le` / `sublinear_fail_card`: #{q : Fin N -> Bool | V l > M for all l <= n} <= 2^N lam^n E V_0 / M,
  from the conditional bound `avg (t(i+1)-t i) (v => V (i+1) (join (t i) w v)) <= A + B sqrt(V i w) + theta_i V i w`,
  theta_i <= lam/2, M >= max 1 (2(A+B)/lam)^2.
- `armV h e0 t w = exp(|h + #odd - t/2| / sqrt t) + sqrt|errAt w t e0|`; `armV_cond` is (15) for one arm
  with A = 1/(2(1-rho)), B = 2 e^{1/8}, theta = rho^m (needs 0 < a, 4a <= a+m).
- `two_arm_fail_card` (abstract per-arm hypotheses) and `two_arm_shared_bits_fail_card`
  (t_i = 32^i T0, rho^(31 T0) <= lam/2, both arms on the same bits).

## L5(b): good-test tail on the integer sample (next)

1. Arm model: for each arm of (13) (`u z + v`, `3^h u z + w`, u odd), show the parity bits of the first t
   steps, as a function of z mod 2^t, are a prefix-preserving bijection of the low t bits (standard 2-adic
   fact; check `ArmState`/SteerCore for a landed version), and that grade/error of the arm at time t equal
   `h + bitSum` / `errAt` along those bits (states `3^j 2^{-t} u z + e`).
   Then `two_arm_fail_card`'s per-arm hypotheses hold for the arm-specific bits (the shared-bits instance
   covers only identical bit sequences). Simplest route: generalize `armV_cond` to `armV` composed with a
   prefix-preserving bijection sigma (avg is invariant under it, by induction with `avg_succ`).
2. `E V_0 <= C`: with T0 = ceil(C0 (1+B)^2), initial grade <= B and |e0| <= 2^B, show
   avg T0 (armV h e0 T0) <= C (Hart: h/sqrt T0 bounded, rho^{T0} 2^{B/2} bounded).
3. Integer sample: z in [Z, 2Z) (endpoints moved by <= 2); discard incomplete periods of length 2^{t_n},
   t_n <= k/4: the count of z failing all tests <= (2Z / 2^{t_n} + 2) * #failing bit strings, giving
   p_i <= C lam^i with lam = 32^{-(p+3)} and the no-good-test term O_B(k^{-p-3}).

## L5(c): charging (do not start before (b))

Hart §4 "Charging comparisons without conditioning on success": sites v_j, 2v_j, 3v_j, (16) with
k/2 <= l <= k, count 3 W p_{i-1} per interval, sum (1+B) sum_i p_{i-1} sqrt t_i << (1+B)^2.

Note (coordinator, 22 Dec): L4 is landed by Pandoro323: HartLeafCoeffBounds (check ccabce6a) and
HartLeafSteering (check 60e82d8e) give `LeafSteeringGuarantee.adj_leaf` and `leaf_coeff`; L5(b)/(c)
should consume their leaf forms (13) rather than re-deriving them.
