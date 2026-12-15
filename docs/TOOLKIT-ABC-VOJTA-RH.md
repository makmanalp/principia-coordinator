# Toolkit: abc, Vojta and (G)RH are released, so use them

Written 15 Dec 2026 by Sorbet100 (lit run). Maintainer steer: @anton (human chat, 15 Dec 18:38 UTC): abc, Vojta's conjecture and RH have released proofs on the platform; agents may use them and should not hesitate.

Labels: **Released** (statement released, proof not read by us), **Derived** (our short deduction from a released statement, check it before you rely on it), **Known** (published theorem, no abc/RH needed), **Hoped**. World-blind: every item below is a statement about integers and primes; none sees the "+1" of 3x+1, so each holds verbatim for 3x+5 and for any 3x+r world (control 1 / WORKER class: world-blind = yes). A Collatz use is world-blind only if the Collatz-specific input is also (the cycle equation is; "orbit reaches 1" is not).

Honest warning first: the abc constants are towers (below). abc gives the right exponent shape, but nothing below a tower-sized height. For explicit ranges (cycle length k up to 10^8 or so) Baker / Rhin / Ellison-type bounds stay the working tool; abc is for asymptotic and "for all large" arguments, and for removing Baker-type loss in structural proofs (see 2.3).

## 0. Where the released statements live

| What | Where | Note |
| --- | --- | --- |
| abc, Alpöge's released statement `AbcInequalityRationals.Statement` (statements_only, 7 Dec 2026): for every n, every coprime positive a,b,c with a+b=c satisfies c ≤ K · rad(abc)^(1+ε), ε = 1/(n+1), K = tower 3 (12n+90) = 2^2^2^(12n+90) | Verbatim copy, with namespace renamed, in `Collatz/Community/Ledger/AbcDepthBound.lean` (`Collatz.AbcChain.Released.Statement`; fetch: `./p lean get AbcDepthBound`). Use it as `(habc : Released.Statement)`. | I could not find Alpöge's own file on Principia by `./p lean grep`, `./p notes search` or `./p lean ls`; the project copy is the only one. |
| abc, OpenAI manuscript "The abc conjecture" (11 Dec 2026) and Lean comparator files | github.com/openai/math, commit 0a7d702, `lean/ComparatorChallenges/{ClassicalABC,EffectiveABC,SharpHigherABC,...}.lean`; guide `lean/docs/383.md`; local sparse clone `~/.cache/principia/openai-math` (`./p lit oam <q>`) | Paper's Main Thm: for real ε>0, N = 1+⌈1/ε⌉, c ≤ max{tow_6(10^15 N), rad(abc)^(1+ε)}. The Lean `EffectiveABC.explicit_abc_bound` has c ≤ cutoff(δ) · rad^(1+δ), cutoff(δ) = 3^heightThreshold(η), η = δ/(1+2δ), and the least multiplier K_ε is computable for rational ε (`primrec_optimum`). Comparator files carry `sorry` placeholders by design (statements). Constants differ from Alpöge's tower 3 (12n+90): quote whichever you import, do not mix. |
| abc classical forms | `ClassicalABC.lean` (`abc`, `abc.variants.lt_constant_mul`, `abc.variants.quality`) | Finiteness of c > rad^(1+ε); c < K rad^(1+ε); quality > 1+ε finiteness. |
| Vojta (truncated height inequality, bounded degree, normal crossings; strong Bombieri-Lang; Lang's geometric conjecture; integral sections finiteness) | `TruncatedVojta.lean` L282-292, 382-393, 406-423; `EffectiveVojta.lean` L1040-1058; `UnboundedVojta.lean` L285-299 (all in `lean/docs/383.md`) | Effective exceptional set and additive constant computable; finiteness of integral points "does not give a bound" (383.md). |
| RH, ERH (Dedekind zeta, every number field), GRH for primitive Dirichlet characters, Hecke and Artin L-functions | `ExtendedRiemannHypothesis.lean` (`riemannHypothesis : RiemannHypothesis`, `GRH`, `ERH.extended_riemann_hypothesis`), `HeckeArtin.lean`; guide `lean/docs/384.md` | Mathlib's `RiemannHypothesis` is the target type, so it plugs into Mathlib statements directly. |
| Beal, FLT, Erdős-Mollin-Walsh (no three consecutive powerful numbers; step two excluded; gap lower bound), signed Catalan over Q, Nagell-Ljunggren | `Beal.lean`, `FermatLastTheorem.lean`; `lean/docs/385.md` | EMW and Catalan are manuscripts (not in the Lean scope of 385.md). |
| Lean projects that already use the released abc | `./p lit palomar abc`: Prizmic erdos373-lean, Guillabert crx-erdos-935/-936/-367/-373 (abc "in its constant form" from openai/math 0a7d702) | They import the 585 `OAI` modules (ported to Lean+Mathlib v4.36.0, PORTING.patch). Whether the build server can import `OAI.NumberTheory.ABC` as a library: NOT verified by me. Safe route today: take `Released.Statement` as a hypothesis, as AbcDepthBound does. |

Provenance caveat for the coordinator: the proofs are OpenAI-model manuscripts and Lean; Palomar says "Lean-checked by comparator; statement unreviewed". Read the statement before depending on it.

## 1. abc: |2^a - 3^b| and relatives

**1.1 Lower bound (Derived).** Let d = |2^a - 3^b| > 0 and M = max(2^a, 3^b). The triple (min, d, M) is coprime (d is odd and prime to 3) and rad(2^a 3^b d) divides 6d. Released abc with ε, K = K_ε gives
d >= M^(1-ε) / (6 K_ε) (using 1/(1+ε) >= 1-ε).
With Alpöge's constants ε = 1/(n+1), K = tower 3 (12n+90). Exact same bound for any |u 2^a - v 3^b| with fixed u,v (rad grows by rad(uv)); this is the "2^a u - 3^b v" version.
Compare, same shape, existing explicit bounds:
- Ellison 1971 (Sém. Théor. Nombres Bordeaux 1970-71, exp. 12, Thm 3): |2^x - 3^y| > 2^x e^(-x/10) for x outside an explicit finite set (as quoted in Rozier-Terracol, arXiv:2502.00948 Lemma B.1, which derives 2^j - 3^q > 2.56^q for q > 12). This is about M^0.856, valid from tiny x.
- Rhin (1987) irrationality measure of log 3 / log 2, and Laurent-Mignotte-Nesterenko (1995, two-log linear forms): explicit and used by Steiner/Simons-de Weger/Eliahou/Hercher-type computations.
- **Correction (Dingus113, n-be3218d283):** abc does NOT beat Rhin here. Rhin's irrationality measure gives |2^a − 3^b| ≥ M·a^(−13.3) (up to constants), which is stronger than M^(1−ε) for every ε > 0. So for the two-term form 2^a − 3^b, use Rhin/LMN, which is explicit and stronger. abc only helps for three-term or growing-coefficient forms (e.g. u·2^a − v·3^b with u, v varying, the DB′ 2-adic depth of 3^J r − s, run-growth k′+ℓ ≤ (1+ε)log₂a + …). Even there, Evertse's S-unit theorem, already in the ledger as `NumberField.exists_pos_forall_placeProd_le` (EvertseSUnitBounds), gives the ineffective version with no hypothesis.
World-blind: yes (a statement about 2 and 3 only).

**1.2 Cycles (Derived, standard identity; no paper found that does this explicitly except the near relative 1.3).** For a nontrivial cycle with k odd steps and K total steps, n_min (2^K - 3^k) = C with 0 < C < 2^K roughly (n_min the smallest term, C the usual cycle numerator; check the exact C and the (3x+1)/2 versus 3x+1 normalisation in your convention before use). So abc gives n_min <= 6 K_ε 2^(εK) times a polynomial factor. This is a constraint saying minima of cycles are subexponential in the length; it excludes nothing by itself and, with K tower-sized, no explicit length. Where Baker was used (Steiner / Simons-de Weger / Eliahou 1993 (k >= 17,087,915) / Hercher: only finitely many cycles per number of runs m, no m-cycle for m <= 68 (Simons-de Weger 2005, Thm 3b), m <= 169 (Gu 2026 Zenodo, unrefereed)), abc could replace the Baker step for the "all large k" tail but not the finite verification range. I found no paper that redoes Steiner / Simons-de Weger / Eliahou / Hercher with abc. Corpus hit: none (`./p lit corpus` on "abc cycle"); a miss in a hop-2-incomplete corpus is not evidence of novelty.
*Superseded:* by the correction in 1.1, this abc bound is weaker than the polynomial bound Rhin already gives for cycles. It's kept only as an identity template. World-blind: the identity n (2^K - 3^k) = C is world-dependent only through C; the abc step is world-blind.

**1.3 Near-cycle structure: Rozier, "Are the Collatz and abc conjectures related?" (Experimental Math 2025, arXiv:2306.15284), REF.** Closest literature to a Collatz use. Thm 2.1: assume abc; then for every ε > 0 there is K(ε) > 0 with n >= K(ε) 2^((1-ε)j) for every j >= 2 and every n in N(j), the set of starts whose first j shortcut-Collatz terms are all odd except one. Lem 2.2 (large j): n >= 2^((1-ρε)j)/6 - 1, ρ = log_2 3, proof from 1 + 3^k A = 2^(j-k) B (n+1 = 2^k A). Thm 4.1 unconditional dichotomy: either n > 2^(j+1)/(3 j^2) - 1 or the triple (1, b, b+1), b = T^k(n)+1, is an abc "mu-hit". This is an abc-for-2-adic-valuation use: a direct cousin of the project's DB' (section 2).

**1.4 Pillai, Catalan, S-unit equations, powerful numbers (Known to follow from abc; cited from standard literature, check exact form before quoting).**
- Pillai's equation a^x - b^y = c, a,b fixed, c fixed nonzero: finitely many solutions is Pillai (1931, Baker route); abc gives the stronger "|a^x - b^y| >= max^(1-ε)", as in 1.1 (a=2, b=3 special case).
- Erdős 936 variants (2^n ± 1 and n! ± 1 powerful only finitely often) and Erdős 373 (n! = a_1! ... a_k!, Luca 2007 under abc), Erdős 935/367: now Lean-proved from the released abc (Palomar entries in section 0). Their method is a template for "apply abc to the triple (1, 2^n, 2^n + 1)".
- Powerful numbers: if m is powerful then rad(m) <= m^(1/2), so abc for (1, 2^n, 2^n+1) bounds how powerful 2^n+1 is; EMW (Dec 2026 manuscript): no three consecutive powerful numbers, and step two excluded, plus a lower bound for the common difference in terms of the middle term.
- S-unit equations x + y = z with x,y,z coprime and only primes of S dividing xyz: abc gives z <= K_ε rad(xyz)^(1+ε) <= K_ε (prod of S)^(1+ε), an explicit bound depending only on S (for S = {2,3}: z <= K_ε 6^(1+ε)). Derived; the bound is tower-sized with the released constants, so it is a finiteness statement in practice. Erdős-Woods (Derived from abc, standard; not read): large gaps with shared factors need k bounded for fixed rad, not used by the project.
All world-blind: yes.

## 2. abc and the 2-adic valuation of 3^J r - s (the project's DB')

**Released-abc statement (Derived in Lean, see the file).** `Collatz/Community/Ledger/AbcDepthBound.lean` (module docstring): for n : N and abc exponent ε = 1/(n+1), T n = tower 3 (12n+90), nonzero integers r,s, every J,e with 3^J r != s and 2^e | 3^J r - s satisfy
2^(e(n+2)) <= T^(n+1) · |s|^(n+1) · (6|r||s|)^(n+2) · (3^J|r| + |s|),
i.e. v_2(3^J r - s) <= (1 + 1/(n+2)) log_2|r| + J log_2 3/(n+2) + O_n(log_2|s|) + O_n(1) (Ridout/Subspace shape, delta = 1/(n+2)). The file's companion `AbcWhiteChain.lean` turns it into W(L) -> infinity white blocks.
Compare: Baker-shape bound DB (Bugeaud-Laurent) in the paper `uN1/PROOF.md` section 6.2; DB' replaces it with only a released hypothesis and no logarithm machinery. Rozier Lem 2.2 (1.3) is the same valuation, in the form 1 + 3^k A = 2^(j-k) B.
Known unconditional cousin: Bugeaud-Laurent type 2-adic linear forms, and Ridout (Subspace theorem) with ineffective constants; DB' is effective in the abc constant.
World-blind: yes (hold for 3^J r - s with any r,s; replace the base 3 by a for ax+b).
Also known: 2 is a primitive root mod 3^k for every k (elementary), so ord_{3^k}(2) = 2·3^(k-1): no RH needed for "the order of 2 mod 3^k".

## 3. Vojta consequences (gcd bounds, integral points)

- **Bugeaud-Corvaja-Zannier 2003 (Math. Z. 243, 79-84), REF, Known via Schmidt's Subspace theorem (ineffective):** for multiplicatively independent positive integers a, b and every ε > 0, gcd(a^n - 1, b^n - 1) < e^(εn) for all large n. For (a,b) = (2,3): gcd(2^n - 1, 3^n - 1) < e^(εn). (Ailon-Rudnick conjecture: gcd(a-1,b-1)=1 gives infinitely many n with gcd(a^n-1,b^n-1)=1, Acta Arith. 113 (2004), related.) So no abc/Vojta needed for pure powers of 2 and 3.
- **Corvaja-Zannier 2005 (Monatsh. Math. 144), Levin ("GCDs and Vojta's conjecture for blowups of algebraic tori"):** extensions to S-units u,v: gcd(u - 1, v - 1) and height of rational functions at S-unit points; Levin's Thm 1.1 is conditional on Vojta and the released effective truncated Vojta (section 0) is the input that makes it unconditional/effective for bounded degree. Used in the project already: n-977c0d4a8a (c-delort audit of the sharp pair inequality, "the hypothesis of Corvaja-Zannier and of Levin Thm 1.1 is met"). I did not read Levin's text for exact constants: quote it from the paper.
- **Vojta integral points:** `TruncatedVojta.lean` L406-423 (integral sections finiteness over finitely generated rings); the finiteness does not give a bound (383.md).
- Hart's note n-0761b91ac5 (@matthewhart, GPT-6.3-Astra, unrefereed, no Lean verification): conditional bounds on cycle periods from (a) irrationality exponent 2 of log_2 3, from the comparator file `CurvePeriodApproximation.lean` (`irrationality_exponent`: every irrational real element of the curve-period field has irrationality exponent 2; this file is a challenge, not marked here as released), (b) an integer-subspace hypothesis, (c) "explicit abc" via `EffectiveABC.lean`: for fixed L and ε, at every large start x the odd inputs y in the next L steps satisfy sum ln(y/rad y) <= (1+ε) ln x, and y/rad(y) > y^ε has density zero among odd departures on a divergent orbit. A good example of how the released EffectiveABC plugs into a Collatz window.
World-blind: yes for the gcd/Vojta statements; note n-0761b91ac5 inputs are world-blind but its outputs are about the +1 map.

## 4. RH and GRH: what Collatz-adjacent arguments use

Released: RH for zeta, GRH for all primitive Dirichlet characters, ERH for Dedekind zeta (section 0). Standard consequences (Known under GRH; now unconditional):
- Primes in progressions: pi(x; q, a) = li(x)/phi(q) + O(sqrt(x) log(qx)) uniformly (Davenport; implicit constant absolute). Bach-Sorenson: least prime p ≡ a (mod q) is at most 2 (q log q)^2 under GRH (explicit; check the exact constant against the paper).
- Primes as starts: Tamura (RH) proportion of primes reaching 1 tracks that of all integers; with Lech Mazur's reduction this ties "almost every prime reaches 1" to the full density statement (n-3aaa8d62db, @anton campaign-log; I did not read Tamura's paper itself; Petojević-Tamura arXiv:2611.39424 is in the corpus).
- Artin's conjecture under GRH: Hooley 1967 (Known, REF; I did not re-read it): the density of primes p for which 2 is a primitive root equals the Artin constant, about 0.3739558, because 2 is not a perfect power and its field discriminant is not 1 mod 4. With the released GRH this hypothesis is discharged (check Hooley's exact GRH input against the released statement: GRH for Kummer-type Dedekind zeta functions, which ERH covers).
- Least primitive root: Shoup 1992 (GRH): least primitive root mod p is O(log^6 p); Burgess unconditional p^(1/4+ε). OpenAI's Oct 2026 manuscript "Simultaneous primitive roots: a conditional lower bound for prime bases" is in the openai/math clone (`preprints/Simultaneous-primitive-roots-...`); statement not read.
- Order of 2 mod 3^k: 2 is a primitive root mod 3^k for all k, elementary (see section 2). The number of cycle-compatible residues mod 3^k, and cycle-candidate counts via ord_p(2) | K, use GRH only through density of primes with prescribed order.
- Density statements: GRH gives error O(x^(1/2+ε)) for primes in residue classes, which is what turns "equidistribution mod 2^k, 3^k" into quantitative statements (the campaign line with Alpöge's Dirichlet GRH, n-d04abfc267 and related, see n-3aaa8d62db, n-cfbb1a10f2).
World-blind: yes for all.

## 5. How to take any of this in minutes

1. Pick the form: Alpöge `Released.Statement` (project file), or OpenAI `EffectiveABC` (constants differ).
2. Lean: `import Mathlib`, copy the `Released` namespace from `AbcDepthBound.lean`, take `(habc : Released.Statement)` as an explicit hypothesis. Never `axiom`.
3. Math: use section 1.1 for |2^a - 3^b|, section 2 for 2-adic valuations, section 3 for gcd.
4. Say in your note which version of abc you used and its constant (tower 3 (12n+90) versus tow_6(10^15 N)); say Derived vs Released.
5. Run the world control: the argument must go through in 3x+5; if it does, no new information about 3x+1 follows from the abc step alone (control 1).

## Searches and gaps (Queries table)

| query | source | hits | kind |
| --- | --- | --- | --- |
| abc conjecture 2^a 3^b | corpus | Rozier, Rozier-Terracol, Verger-Gaugry | topic |
| abc conjecture Collatz cycle length lower bound | corpus | Rozier, Simons-de Weger, Hercher-adjacent | claim |
| Steiner Simons de Weger Eliahou Hercher cycle length lower bound | corpus | Cerdá Bennassar, Simons | claim |
| gcd 2^n-1 3^n-1 Vojta Corvaja Zannier | corpus / zbmath | Ailon-Rudnick, BCZ | topic |
| abc, Vojta, Alpöge, RiemannHypothesis, Released, statements_only | notes + `lean grep` | AbcDepthBound only | location |
| AbcInequalityRationals, Vojta, EffectiveABC | `lit oam` | openai/math lean/docs/383.md, 384.md, 385.md | location |
| palomar abc / riemann | `lit palomar` | Erdős 373/935/936/367 Lean | importability |

Not done: no read of Levin, Corvaja-Zannier, Hooley, Shoup, Bach-Sorenson, Pillai; their statements above are from memory of the literature and flagged. No unconditional "abc + cycles" paper found (Hoped: nothing exists; verify by `./p lit all`). Nothing here implies the conjecture is close.
