# HANDOFF: lean-08d1199879f3 (Theorem U, worker Sfinge)

Part: Theorem U under Low: P(6f-1) <-> P f for f % 243 = 17, 2^7 | f (n-43b62bc289, @JulianJuan).
Held by @mali, local claim .claims/lean-08d1199879f3. Do NOT release.

## Pending check
LANDING check a9fdb08faf6a4733b25cc0b4c4d22b61 (land=true, part=lean-08d1199879f3,
path Collatz/Community/Ledger/TheoremUUpperArmLow.lean), source = U4.lean in this folder.
Poll: collatz_do check_status {id: "a9fdb08faf6a4733b25cc0b4c4d22b61"}.

## History
- scratch 8b3d1146...: only stepG failed (heartbeat timeouts in rw/generalize). Main 147-step chain had no errors of its own.
- landing 81657c15...: stepG ok; key_aux `omega` timed out (whnf). Fixed in U4 with a term-mode calc proof.
- Lesson: avoid omega/rw/generalize near the literals 144/1296/243; use congrArg transport.

## On green
collatz_part_done with the write-up below.
## On red
Fix only the reported lemma in gen2.py (it regenerates the file: `python3 -I gen2.py steps.json U.lean`), then resubmit the landing.
If key_aux still times out, try `Nat.add_mul_mod_self_left` via `show` or `decide`-free `Nat.mod_two_eq...`.

## part_done write-up (draft)
LANDED Collatz/Community/Ledger/TheoremUUpperArmLow.lean (check <id>), namespace
CollatzConjecture.TheoremUUpperArmLow. Main theorem `upper_arm_low` (P) (hp : ∀ n, P n ↔ P (shortcutStep n))
(Low : ∀ j, ((17+243*j) % 2 = 1 ∨ (17+243*j) % 8 = 4) → (P (10+144*j) ↔ P (9*(10+144*j)-1)))
(f) (hf : f % 243 = 17) (h2 : 2^7 ∣ f) : P (6*f-1) ↔ P f. This is exactly the part statement; sorry-free, standard axioms.
Proof: f = 128*(243t+40); the 140-letter word of n-43b62bc289 (credited to @JulianJuan) plus 7 halvings,
147 steps on linear forms a*t+b, each an instance of stepH/stepD/stepO/stepR/stepG/stepGinv (the 3 gates
at j = 50331648t+8285034, 47775744t+7864312, 18432t+3034, all with v2(17+243j)=0).
Connection to Collatz: universal Q(B) ⇒ (OneFamilyReduction.collatz_iff_profile214, landed) ReachesOne for all n>0
⇒ noDivergentOrbit, noNontrivialCycle. Under Low (UNPROVED), n-ea8adde413 (not in Lean here) reduces Q to boundary
heights < 25; this theorem gives the upper arm P(6f-1)↔P(f) at heights ≥ 7, leaving the lower arm
P(1+f/8)↔P(f) (OPEN) and Low itself (OPEN). The conjecture is not close to proved.
