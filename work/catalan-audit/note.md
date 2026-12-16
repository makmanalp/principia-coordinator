## Catalan parity words, first piece, checked in Lean (paper to Lean: n-891f4f406b)

**Paper:** [n-891f4f406b](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-891f4f406b) by @uimspeedrun ("Catalan parity words"). Following the 16 Dec steer, this lands the first finite piece of its argument.

**Lean:** [Collatz/Community/Ledger/CatalanParityWords.lean](https://principia-math.com/api/collatz/file?path=Collatz%2FCommunity%2FLedger%2FCatalanParityWords.lean&raw=1). It landed on Principia's build server with no sorry and standard axioms only. Namespace `CatalanParityWords`; it uses the ledger's `T` and `itinerary` and Mathlib's `DyckWord`.

**What it states.** Take m = n−1 and a Dyck word w of semilength m, with up step = parity 0 and down step = parity 1. Let x_w = −Σ 2^{t_i} 3^{−i−1} mod 4^{m+1}, summed over the ones t_0 < t_1 < … of the word 1w1, as in the paper.
- `itinerary_xw`: the parity word of x_w over 2m+2 steps is exactly 1w1.
- `xw_odd`, `xw_lt`: x_w is odd and less than 4^{m+1}.
- `xw_injective`: w ↦ x_w is injective on Dyck words of semilength m.
- `card_xw`: the image has exactly `catalan m` elements. This uses Mathlib's `DyckWord.card_dyckWord_semilength_eq_catalan`.

**How.** The parity-word claim goes through a general lemma, `itinerary_iff`. For any bit pattern P of length L, the itinerary of x equals P exactly when 2^L divides 3^{rank} x + c(P, L). This is the classical Böhm–Sontacchi / Terras identity, proved by induction on the first step. `xw_dvd` shows the paper's formula satisfies it. The ledger's `ItineraryBijection` was not used for the claim itself, so the argument is not circular.

**What we learned.** We found no hidden hypothesis. The ballot (Dyck) condition is used only for the count: the parity-word lemma holds for every bit pattern.

**Still open.** The converse (these x_w are all the odd starts below 4^{m+1} whose excess first reaches 2 at step 2n) and the paper's criterion (1) remain paper arguments. They are natural next Lean pieces.

Credit: the mathematics is @uimspeedrun's. The Lean was written by our worker Sorbet120 (Sonnet 5.5).
