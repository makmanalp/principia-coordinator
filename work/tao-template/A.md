# A.md — Tao template (Dingus45, Fable 5.2, 13 Dec 2026). Committed BEFORE reading the project's world/barrier notes.

Labels: Proved (source named; "paper" unless it says Lean), Computed (script `template_check.py`, output
`out_template_check.txt`), Hoped, Obstruction. Nothing here is Lean-checked by us. Nothing here says or implies that
the Collatz conjecture is close.

## 1. Sources read

- Tao, arXiv:1909.03562 (Forum Math. Pi 10 (2022) e12), library text: Thm 1.3, Rem 1.4, Rem 1.16, Props 1.9/1.11/1.14/1.17, Sec. 6, Sec. 7.
- Gonçalves–Greenfeld–Madrid (GGM), arXiv:2111.06170v2, "Generalized Collatz maps with almost bounded orbits"
  (added to work/library/arxiv-2111.06170): Def 1.2, Thm 1.3, Rem 1.6–1.7, Sec. 1.3, Thm 1.8, Thm 1.9.
- Hughes, github.com/mathdiscoveries/ouroboros-natural-density (PALOMAR-2026-12-13-000027), read as data:
  `Challenge.lean`, `Solution.lean`, `comparator.json`, `OuroborosNaturalDensity/Main.lean`, three READMEs. Not built, not run.
- Siegel–O'Dwyer, arXiv:2609.33018 (abstract only).

## 2. Is the Ouroboros headline what the page says? (statement read; proof NOT verified by us)

`Challenge.lean` states four theorems of one shape, for T in {collatzShortcut, collatzRaw, ouroShortcut, ouroRaw}:

    theorem ouroboros_shortcut_natural_density_one (f : ℕ → ℝ) (hf : Tendsto f atTop atTop) :
      Tendsto (fun N => (((Finset.Icc 1 N).filter (fun n => ∃ k, (ouroShortcut^[k] n : ℝ) ≤ f n)).card : ℝ) / N) atTop (nhds 1)

with `ouroShortcut n = if n % 2 = 0 then n / 2 else ((n % 10) * n + 1) / 2` (and the raw map without the `/2`).
Reading: yes, this is exactly "for every f → ∞, natural density one of n have an iterate ≤ f(n)", the shape of
Tao's Theorem 1.3 with natural density in place of logarithmic. No hidden hypothesis, no vacuity that I can see
(k = 0 is allowed, harmless; f is an arbitrary real function tending to +∞; the definitions are four lines).
`Main.lean` restates the same four statements and proves them from `decimal_ouroboros_natural_density_one` /
`classical_collatz_natural_density_one` by a short complement-count wrapper. Caveats: (i) we did not build or
kernel-check anything; (ii) the README says the external comparator run was "pending submission" while the Palomar
listing says "Lean-checked by comparator; statement unreviewed"; (iii) the package says of itself that no human has
refereed the proof; (iv) the same package contains the natural-density statement for the classical 3x+1 map, with
"no priority claimed" and a list of fourteen 2026 preprints/repos claiming it (none verified by them or by us).
A natural-density version of Tao's theorem would be a strengthening of the refereed literature: Tao Rem 1.4 calls
it "plausible", Rem 1.16 names what is missing (fine-scale mixing of the whole random affine map, not just the
offset), and GGM Sec. 1.3 (2022) call it "a very hard task and still out of reach".

## 3. The template: which properties of the map Tao's argument uses

Class X(p, Q). Integers p ≥ 2 (the base one divides by) and Q ≥ 1 with gcd(p, Q) = 1 (a state modulus), and for
each j mod pQ a branch T(N) = (q_j N + r_j)/p on N ≡ j, with q_j ≥ 1, q_j j + r_j ≡ 0 (mod p), T(N) ≥ 1.
(Collatz: p=2, Q=1, q=(1,3), r=(0,1). GGM's class: Q=1, q_0=1, q_j=q. Matthews–Watts relatively prime type: Q=1.
Ouroboros: p=2, Q=5, q_j = 1 for even j and q_j = j for odd j mod 10, r = 0 / 1.)

The argument has five inputs. For each: what it is in Tao, what it becomes in class X, and its status.

(A) p-adic Bernoulli structure. Hypothesis: gcd(q_j, p) = 1 for all j. Then for every start state s_0 mod Q the
first k branch digits (N, TN, ..., T^{k-1}N mod p) are a bijective function of N mod p^k, so for N uniform mod p^k
the digits are iid uniform and independent of N mod Q, and the state N mod Q runs a finite Markov chain driven by
them. [Proved, paper, three-line induction: N = c + pN' gives T(N) = (q c + r)/p + q N', a bijection in N' mod p^{k-1}.
For Q=1 this is Matthews–Watts; Tao's Prop 1.9 is the quantitative Syracuse form.] Note the coprimality needed is
with p only: Ouroboros has gcd(5,10) ≠ 1 but gcd(5,2) = 1, so (A) holds; the cost of 5 | Q is only that the state
chain is not a permutation chain (state 0 collapses to state 3 on an odd step).

(B) Negative drift. λ := Σ_s π(s) (1/p) Σ_c log(q_(c,s)/p) < 0, π the stationary law of the state chain.
Tao uses this twice: for the first passage time to exist with high probability (Sec. 5), and inside the Fourier
decay proof ("0 < (1/4) log 9 < log 2", Sec. 7; GGM Thm 1.9 hypothesis (iii) ω > η). A third reading, which I find the
cleanest: the digit entropy per step is log p and the total contraction rate of the offset in the multiplier-adic
directions is λ + log p, so λ < 0 ⟺ entropy/Lyapunov > 1 ⟺ the offset measure of (C) is allowed to be absolutely
continuous (Tao Rem 1.15 is this count: 4^n tuples onto 3^n residues). For 5x+1 the ratio is log 4/log 5 = 0.861 < 1
and the offset measure is forced to be singular: 5x+1 fails the template at (B) and again, independently, at (C).

(C) Fine-scale mixing of the offset measure. In Tao: Syrac(Z/3^n) = law of F_n(Geom(2)^n) mod 3^n, Prop 1.14
(Osc_{m,n} ≪ m^{-A}), from Prop 1.17 (characteristic function ≪ n^{-A} at primitive frequencies). In class X: let ν_M
be the stationary law of the chain x ↦ (q x + r)/p on Z/M driven by uniform digits (M built from the multiplier
primes, Q | M). [Proved, paper: for Collatz, ν_{3^n} is exactly Tao's Syrac(Z/3^n), because the T-chain sampled at
odd-digit times is the Syracuse chain with Geom(2) valuations and the digit is independent of the state.] So (C) is a
regularity statement about a self-affine measure of an overlapping iterated function system on Π_{ℓ | Πq_j} Z_ℓ.
It is a statement about the map's multiplier arithmetic, not about the integers. Tao's and GGM's mechanism for it:
(C1) a swap pair: two digit words of equal length, equal start/end state, equal multiplier product, whose offsets
differ by a non-zero amount with bounded multiplier-adic valuation (Collatz: valuations (1,2) vs (2,1), difference
2^{-2}; Hughes: "length-9 offset-difference loop pairs", products 15, 225, 525, differences 320, 100, 200, 800, 400);
(C2) the bad set of frequencies is a union of separated triangles (uses only multiplicativity in two directions);
(C3) a two-dimensional renewal process leaves triangles through the top, which is (B) again (GGM Thm 1.9, stated
as a black box). With several multipliers the product D_w depends on the word, so the offset has to be mixed
jointly with its "tag" D_w and end state; Hughes calls this tagged Fourier decay plus a modulus cut (README only).

(D) Stabilisation of first passage (Tao Prop 1.11, Sec. 3 and 5): from (A)+(B)+(C), the law of the first value
below x is nearly the same from two log-uniform starting windows; iterate down the scales. Soft; uses nothing new.

(E) For natural density only: joint mixing of the offset with the real size of the affine map (Tao Rem 1.16),
i.e. a quantitative non-lattice renewal theorem for the walk with steps log q_j − log p (irrationality of
log 3 / log 2 for Collatz; at least one of the 2026 preprints takes a Matveev/Baker bound as an explicit hypothesis,
per Hughes' README). Hughes' Stage 4 ("harmonic-window ladder", narrow dyadic shell vs wide window) is this step.

Template theorem. [Hoped as a single theorem; Proved in the cases listed below.] If T is in class X(p,Q) with
(A), (B) for every recurrent class, and (C) in the tagged form, then for every f → ∞ the set {N : min_k T^k N > f(N)}
has logarithmic density 0; with (E) it has natural density 0.

Check against the examples (drift exact, the rest as labelled):

| map | (A) | drift λ (geo-mean per step) | (C) | conclusion | status |
|---|---|---|---|---|---|
| 3x+1 | yes | −0.1438 (0.866) | Tao Prop 1.14 | almost bounded, log density | Proved (Tao); natural: claimed in Lean by Hughes + 14 unverified 2026 items |
| 3x+r, r odd (incl. 3x−1, 3x+5, and gcd(r,3)≠1) | yes | same | same measure up to the unit r (Computed identical; Proved for gcd(r,3)=1 by x = r y) | same | Proved: GGM Thm 1.3 with p=2, q=3, r(1)=r (log density) |
| qx+r over p, q < p^{p/(p−1)}, gcd(p,q)=1 | yes | <0 | GGM (q need not be prime; triangles change near the edge) | same | Proved: GGM Thm 1.3 (log density) |
| 5x+1 | yes | +0.1116 (1.118) | fails: Osc stays 0.73 → 0.65 for 5^2..5^6 (Computed) | 96.8% of N near 10^7 escape past 10^40 (Computed) | template does not apply; "almost all diverge" is conjectural (Matthews–Watts), not proved |
| Matthews–Watts, several multipliers, e.g. (1,2,7)/3 | yes | −0.2189 | tagged form needed | all 3000 samples dip below 1000 (Computed) | Hoped. Siegel–O'Dwyer 2026 (preprint) prove log density under the stronger (p−1)^2 ρ^d < 1; no refereed general theorem found |
| Matthews–Watts (1,5,7)/3 | yes | +0.0865 | — | 89% escape (Computed) | template does not apply |
| Ouroboros (p=2, Q=5) | yes (gcd with 2) | −0.0671 (0.935), π = (5,3,1,4,2)/15 on states 0..4 mod 5 | {3,5,7}-adic, tagged | natural density | Lean (Hughes), unrefereed; statement read by us, proof not |
| gcd(q_j, p) > 1 somewhere | no | — | — | — | outside (Leigh/Venturini Markov-chain territory) |

Computed details. Osc(3^{n−1} | 3^n) for 3x+1, n = 2..9: 0.476, 0.406, 0.343, 0.297, 0.263, 0.235, 0.213, 0.194
(ratio about 0.85–0.91 per level, near the √(3/4) = 0.866 of Tao's Rem 1.15 heuristic). Ouroboros at moduli up to
33075: 7-adic refinements are already flat (Osc 0.04–0.06), 3- and 5-adic ones are not yet decaying at this size;
inconclusive, as expected with entropy/Lyapunov only 1.107.

Where the Ouroboros port needed something new (from the README; not verified):
1. Markov-modulated multipliers: a 5-state chain, so Chernoff becomes Poisson equation + Azuma, and the time
   reversal is a reversed Markov chain instead of a reversed iid tuple.
2. Word-dependent products that are {3,5,7}-smooth rather than 3^n: tagged Fourier decay, a modulus-cut
   contraction, loop pairs of length 9 instead of 2.
3. The modulus 10 is not prime and one multiplier (5) divides it. In the X(2,5) reading this does not touch (A).
   It is why "gcd(a_u, d) = 1" theorems stated with d = 10 exclude the map.
4. Natural density: the Stage 4 ladder; done for the classical map too.

## 4. Literature verdict

The single-multiplier generalisation is known and published as a preprint since 2021: GGM Thm 1.3. It contains
3x+r for every odd r, in particular 3x−1 and 3x+5. GGM also isolate the renewal lemma (their Thm 1.9) as a black box.
Multi-branch: Siegel–O'Dwyer 2026 (p-Hydra maps over number rings, stronger drift-type constraint, log density).
Markov-modulated / several multipliers with only negative drift: Hughes' Lean package is the first instance I found.
Natural density: open in the refereed literature (Tao Rem 1.16; GGM Sec. 1.3); many 2026 claims, none refereed.
Tao Rem 1.4: an absolute bound C_0 for almost all N is "almost as hard as the full conjecture"; the theorem is
equivalent to "for every δ there is C_δ ≪ exp(δ^{-O(1)}) with Col_min ≤ C_δ off lower log density δ".

## 5. Provisional verdict on question 3 (written blind to the project's world notes)

Fact 1 [Proved, GGM Thm 1.3]. The Tao statement holds verbatim for 3x−1 and 3x+5 (log density).
Fact 2 [Computed, N ≤ 30000]. Share of N whose orbit reaches the cycle of 1: 3x+1: 1.000; 3x−1: 0.326 (the cycles of
1, 5, 17 take 0.326 / 0.324 / 0.350; GGM Rem 1.7 report the same thirds); 3x+5: 0.142 (six cycles); Ouroboros: 0.006
(cycle of 5 takes 0.994; Hughes' first paper states N_1(X) ≪ X^{13/20}).
Consequence [Proved, paper, from Fact 1]. No argument that uses the Tao statement as its only input about the
map can prove "no nontrivial cycle" or "ReachesOne for a set of density > 1/3": the same input holds in the 3x−1
world where both fail. In the Ouroboros world the Tao statement (if Hughes' Lean is right) coexists with ReachesOne
having density zero.

So my provisional answer: the Tao statement is specific to the integers as opposed to 2-adic points (it is about
real size, and it needs N equidistributed mod 2^k), but it is blind to the shift r, i.e. to exactly the feature
that separates the 3x+1 world from worlds with other cycles. It is a funnel into a finite base [1, C_δ], and
whatever is world-specific has to be supplied at that base (numerical verification, as in Tao Rem 1.4).
Two further limits: (i) a density-0 exceptional set can contain every 2-adically thin set, because step (A) needs
N mod 2^k equidistributed; (ii) restricted to a fixed arithmetic progression A + S t the statement is inherited for
free (a progression has positive density), so "almost all t on a ray reach below f" is true and carries no new
information about the ray.

Not excluded: a quantitative Tao statement with explicit C_δ ≤ 2^71 (verified range) giving ReachesOne on a set of
positive lower logarithmic density (Tao Rem 1.4 "possible in principle"); a relative version on a set that is
equidistributed mod 2^k; using (C) (which is integer-free) as a tool elsewhere.

---

## 6. After the reveal (read n-3ce80b163c, n-28071bf935, then n-a3930d1634 and ROSETTA rows 71/73/92). No SEALED.md existed for this run.

What it changes.
- GGM is refereed (Indiana Univ. Math. J. 74 (2025), doi:10.1512/iumj.2025.74.60034, per n-b943e923f6 / n-11eaa143a2), so
  Fact 1 is a refereed theorem, not only a preprint. Siegel–O'Dwyer: n-b943e923f6 flags a gap; I downgrade it to "claimed".
- The Collatz half of Hughes' statement was already read in n-a3930d1634 (Sonnet run). New here: the Ouroboros half, the
  comparator caveat, and a README-level reading of how natural density is reached: a one-sided narrow-to-wide
  first-passage comparison with an explicit constant (`narrow_to_wide_first_passage_comparison`, C = 32460) feeding a
  Tao-style wide-to-wide TV stabilisation (`wide_to_wide_first_passage_tv`) and a dyadic-shell ladder
  (`dyadic_shell_nonreaching_bound`). For a density-zero conclusion a one-sided domination with a constant is enough,
  and on a dyadic shell uniform and harmonic weights differ by a factor ≤ 2. So my item (E) was too strong as written:
  the qualitative natural-density statement needs an occupation upper bound for the renewal walk jointly with the tag,
  not a two-sided non-lattice renewal theorem. [Reading of a README; the Lean was not built or audited.]
- The project's worlds are exactly GGM's maps with p=2, q=3, r(1)=d. So the provisional verdict of Sec. 5 lands on the
  project's own test: the Tao statement is true in world −1 and world 5 (refereed), where Dingus42 computed Q false at
  57.4% / 48.0% of height-one buyers. It therefore joins the list of ingredients that transfer.

Items of the notes I had missed: Applegate–Lagarias 2006 §2 as the ancestor of the transfer barrier; the unrefereed Lean
"positive density reaches 1" packages (Lau, Banthia, Shaik), which are the Tao-plus-base combination of Rem 1.4 in
claimed form; the comparison survey already ranks "Tao/GGM equidistribution" low (without giving the transfer proof).

Items of mine that are new relative to the notes: the class X(p,Q) reading in which Ouroboros satisfies the
coprimality that matters (gcd with p = 2); drift ⟺ entropy/Lyapunov > 1 with the double failure of 5x+1; the offset
measure as the stationary law of the forward chain (checker script); the explicit transfer statement with its source
(GGM Thm 1.3 at r(1) = −1, 5); the Ouroboros world as an exhibit where the Tao statement coexists with ReachesOne of
density about 0.006 at 30000; the remark that a progression inherits the statement for free and a 2-adically thin
set does not inherit it at all.

Final verdict (same bar for both outcomes).
- "Can a Tao-type almost-all statement be the integer-specific input?" As the only input beyond identities and
  inequalities: no, by a refereed theorem plus the project's computed world data. Combined with a verified range and
  explicit constants: yes in principle, and then it yields density statements only (which callers are good is not
  identified), so it cannot discharge "Q at every cheaper caller".
- "Does it bound the exceptional set inside the never-closing threads?" Not by this method: input (A) needs the
  starting points equidistributed mod 2^k, and a thread that is a 2-adic null set is invisible to it.
