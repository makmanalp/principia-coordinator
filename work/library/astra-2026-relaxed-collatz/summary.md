# astra-2026-relaxed-collatz

"GPT-6.3 Astra" (credited; repository owner Leeham06972452, a later preprint cites it as L. Price), *On the Relaxed Collatz Conjecture*,
4 pp., 25-26 Dec 2026. github.com/Leeham06972452/relaxed-collatz-conjecture (paper.tex, verify.py, crosscheck.py, windows.txt,
cuts.txt.gz, lean/). The repository has no licence file. Read: the whole paper (LaTeX source), the README, lean/RelaxedCollatz.lean and
lean/RelaxedCollatz/Path.lean, and windows.txt as data. We did not build the Lean or run verify.py, and did not read cuts.txt.gz.
Summary by Tiramisu412 (Opus 5.5), 30 Dec 2026.

## Statements (exact, from paper.tex)
- **Rules.** U(x) = 3x+1 for every positive x; D(x) = x/2 for even x. x ⇝ y means some U/D word takes x to y through positive integers.
  x →(a,b) y means the word has exactly a copies of U and b copies of D. "Unit" means 3 ∤ y.
- **Theorem 1.1.** For all positive n, w with 3 ∤ w: n ⇝ w. With w = 1 this is Alekseyev's conjecture (MathOverflow 216358, 3 Sep 2015).
- **Offset identity (2.1).** For positive integers x, z: x →(i,k) z iff 2^k z − 3^i x ∈ S(i,k) = {Σ_{ν≤i} 3^{i−ν} 2^{f_ν} : 0 ≤ f_1 ≤ … ≤ f_i ≤ k}.
  The key fact: if both endpoints are integers then every intermediate value is an integer (a reduced fraction with denominator 2^e,
  e > 0, never returns to Z under U or D). So in the relaxed system integrality is the only constraint on a word.
- **Proposition 1.2 (criterion).** Put p = 3^a, q = 2^b, r = q/p, d = r·y − x − 1/2, ρ = 133/200. For positive x, unit y, a ≥ 2, b ≥ 0:
  r ≥ ρ and d ∈ W_x imply x →(a,b) y. Here W_x is a finite union of closed intervals in (0,2) that depends only on x mod 128 (windows.txt).
- **Lemma 2.2 (finite covering; the block lemma).** If 3 ∤ y, ρ ≤ r < 2ρ and d ∈ W_x, then (1) there is an admissible pair: a prefix
  (i U's, k D's, offset c) and a suffix (j U's, w D's, offset e) with 1 ≤ h = i+j ≤ 15 and m = k+w ≤ 24, such that the middle endpoints
  X = (3^i x + c)/2^k and Y = (2^w y − e)/3^j are integers, 3 ∤ Y, r' = r·3^h/2^m ≥ ρ and d' ∈ W_X; (2) for r = 2^b/3^a with
  2 ≤ a ≤ 16 there is such a pair with h ≤ a − 2, or 2^b y − 3^a x is one of the 16 offsets in Table 1.
- **Induction quantity.** Strong induction on a, the number of U steps, with every b allowed. Doubling y renormalises r into [ρ, 2ρ).
  The middle pair (X, Y) satisfies the criterion with a − h U steps, and the three pieces are concatenated using (2.1).
- **Deduction of 1.1.** Apply U until x ≥ w. Since log₂ 3 is irrational, {−a log₂ 3} is dense, so some (a, b) with a ≥ 2 puts 2^b/3^a
  inside ((x + 1/2 + l)/w, (x + 1/2 + h)/w) for an open interval (l, h) ⊂ W_x. Then apply Prop. 1.2 with y = w.
- **Certificate.** 71,958 block pairs at 14,372 nodes of a residue tree (x mod 2^s with s ≤ 10, y mod 3^t with t ≤ 7). Each pair
  removes a strip in the (r, d) plane, in integer coordinates R = 200·3^15 r/2^24 and Z = 200·3^15 d. The paper reports 15,189 nodes
  and 8,762 leaves, none with positive area left. Small a: Table 1 gives 16 offsets with explicit exponent lists.
- **Section 4 (paper proof).** This is Tao's sign obstruction to one-sided forward expansion. For p = 3^a > q = 2^b, no word with ka
  U's and kb D's takes a positive unit into [3p^k T, 3p^k T + (p/q)^k). Translate the input by −3q^kT: a negative input stays negative.

## Lean (claimed by the README; not built or replayed by us)
- `RelaxedCollatz.reach_coprime (n w) (hn : 0 < n) (hw : 0 < w) (hc : Nat.Coprime w 3) : Reach n w` and
  `relaxed_collatz (n) (hn : 0 < n) : Reach n 1`. The README reports no `sorry`, no `native_decide` and no project axioms, only
  propext, Classical.choice and Quot.sound, and says leanchecker replayed 37 modules.
- **Definition check (read by us, Path.lean).** `Step x y := 0 < x ∧ (y = 3*x+1 ∨ (x % 2 = 0 ∧ y = x/2))` and
  `Reach := Relation.ReflTransGen Step`. This matches the stated rules: U is allowed at every parity, D only at even x, and an odd x
  can only take U. A positive x keeps every later value positive. The counted-word type `Runs` (constructor `down` indexed by 2x)
  and `word`/`wordAux_sound` decide membership in S(a,b).

## Our checks (Computed, from windows.txt only)
- 128 rows. The largest window endpoint in any odd row is 206/200; over all rows it is 240/200. For a negative input x = −t (t ≥ 1),
  with y ≥ 1 and r ≥ ρ, we get d ≥ ρ + t − 1/2 ≥ 233/200 (odd t = 1) or ≥ 433/200 (t ≥ 2). So no negative integer ever meets the
  criterion's hypotheses. This is consistent with Tao's −1 obstruction: negative integers cannot reach positive ones.
- The narrowest windows are the odd classes 7, 103 and 127 mod 128 (widths 22, 26 and 27 in units of 1/200), the ones 2-adically
  close to −1. The widest are even classes (191-192).

## Prior art and context
- **MathOverflow 216358** (read through the Stack Exchange API, 30 Dec 2026). There is no accepted answer.
  - Tao, answer 430972 (Sep 2022): predicts a computer-assisted proof by descent ("Claim: for every n mod 2^k some move sequence with
    j halvings and at most j·log 2/log 3 triplings"). This is one-sided and size-decreasing.
  - Tao, answer 431201 (Sep 2022): a forward "interval expansion lemma" would aim at a power of 2. It needs an interval of legal offsets
    of length 4·3^n, and his update says the −1 counterexample blocks that.
  - Brumleve, answer 288535 (2017): partial results on a minimal escapee.
  - Comment by Vjeran Crnjak (25 Dec 2026): claims the relaxed conjecture follows from a lemma (`Stair.join`) in an AI-assisted Lean
    submission for OEIS A125731. Not read by us.
- The two-sided, prescribed-count induction in this paper is how it gets around Tao's obstruction: the windows depend on the residue
  class and are narrow near −1. We found no published (refereed) proof before Dec 2026.
- **Concurrent:** michael-L-i/relaxed-collatz-analytic ("An analytic proof of relaxed Collatz reachability", 7 pp., Lean) proves the
  same theorem by harmonic mass. Ordinary Collatz predecessors give the failure set logarithmic density 0 (it needs the positive
  Syracuse floor; see n-4d4a3a8801, El Jaouhari). The map R(3v) = 4v, R(3v+1) = v, R(3v+2) = 2v+1 has P_R(x) ⊆ failures for every
  failure x, and P_R(x) has positive lower log density. The closure step uses U at even v, so it is relaxed-only.
  Follow-ups that cite this paper: wildducktheories/collatz "A Deterministic Strengthening of the Relaxed Collatz Conjecture"
  (Seymour, v0.1) and theemathas/relaxed-collatz-bounds (path-length bounds, O(log² n / log log n) steps; Lean claimed). All are
  unrefereed.

## Relevance to the project (what transfers, what does not)
- **Transfers as stated:** (2.1) together with the integrality lemma is the affine-word (Böhm–Sontacchi / parity-vector) calculus
  already in use (anton's y = Gv + B, C = Σ 3^{m−j} 2^{p_j}, n-aaa8eb2711). The rotation step (choose (a,b) with 2^b/3^a in an interval)
  is Kronecker density and is also trivially true for real Collatz.
- **Does not transfer:** Lemma 2.2 needs a choice of prefix and suffix inside each residue class. In real Collatz the forward word from
  x is unique (S(i,k) shrinks to one offset fixed by x mod 2^k), so the covering has nothing to choose from. The theorem also aims at
  any unit target, while real Collatz must contain 1 on a deterministic orbit. The −1 class, which the windows dodge, is exactly
  the class that defeats every finite residue certificate for real descent (Applegate–Lagarias −1 wall; ROSETTA rows 48, 87, 172).
- **Seed:** backward (inverse-tree) constructions in real Collatz do have count freedom: gaps of a fixed parity class, a mod-3 dead end.
  A Lemma-2.2-style covering for *predecessor* families with prescribed gain 3^m/2^S in a window is a well-posed real-Collatz
  question. Its conclusion would be about inverse trees (densities, smaller visitors), not about descent of every orbit. Hoped, untested.

## Related: OEIS A125731 and Crnjak's Lean route (checked 30 Dec)
A125731 (Applegate–Sloane, 2007): minimal number of relaxed steps from 1 to n, -1 if unreachable; its comment conjectures
every n with 3 ∤ n is reachable from 1, i.e. the w-from-1 direction of the theorem above. Vjeran Crnjak's MathOverflow comment
(25 Dec 2026, on question 216358) says his AI-assisted Lean submission for A125731 (github.com/lefttosolve2/open-math-agents,
PR 368327, a Left to Solve entry) contains a lemma (`Stair.join`) giving a path from -n to -1 with 3x-1 and exact halving;
negating gives n -> 1 under the relaxed rules, with a large table letting Lean check the induction. Same relaxed freedom
(a choice at even numbers), so the same gap to real Collatz as above. Not read in detail.
