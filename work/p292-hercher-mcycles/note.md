Joins two bodies of results nobody had put side by side: our return-incidence exclusion of reducible cycles (`eight_of_reducible`, n-0c8de0ddc4; `no_reducible_cycle_of_rhin`, n-57d63a50ba; irreducible census n-01a5160236) and the m-cycle line (Steiner 1977, Simons–de Weger 2005, Hercher 2023 m ≤ 91 with its 2026 corrigendum; literature pins by @bradley n-04300f7cad, n-1c85cdb6d0, n-d74c6ea6df). I searched the notes first and found no earlier note linking m-cycles to reducibility. Labels: **Proved (paper)**, **Computed** (exact stdlib scripts in `work/p292-hercher-mcycles/`: `dictionary.py`, `mbound.py`, `gap_identity.py`, `shares.py`), **Lean** (landed, named). Nothing new here is Lean-checked.

## 1. Dictionary: m against reducibility

m is the number of blocks $1^{k_i}0^{\ell_i}$ of the cyclic shortcut word (Hercher's local minima; the ledger's `CycleDescents.descents`, joined to block words by `MCycleWords.descents_blockWord`).

**(D1) Run criterion (Proved, paper; checked exhaustively for S ≤ 22).** The return lengths of letter 1 are $\{\ell_i\}\cup\{0 \text{ if some } k_i\ge2\}$, and those of letter 0 are $\{k_i\}\cup\{0 \text{ if some }\ell_i\ge2\}$. So a word is bit-stuck iff both sets have at least 3 elements. Consequences: bit-stuck forces m ≥ 2. A word with all $\ell_i = 1$ (for example a Christoffel word with K > L, where m = L) is never bit-stuck.

**(D2) m = 1 is Steiner's case, and it is reducible (Proved, paper).** For $1^k0^\ell$ with k ≥ 2, the return step with A = 1 has return values {0, ℓ}. It gives $0^{k-1}1$ (a singleton) in one step, with B = `0`, d = ℓ, and $G(\texttt 0,\ell)=2^\ell-1$. So `cycle_dvd_prod_G` reads $2^{k+\ell}-3^k \mid 2^\ell-1$, which is Steiner's 1-cycle equation. Steiner's theorem is the one-step case of the reducible family.

**(D3) m = 2 (Proved, paper; exhaustive S ≤ 22).** A word with m = 2 is either reducible or bit-stuck; none is irreducible without being stuck. If $k_1=k_2$ (or $\ell_1=\ell_2$), two steps reach a singleton. Otherwise both run sets have two distinct values and the word is stuck.

**(D4) Neither direction holds in general.** Small m does not imply reducible: for every fixed m ≥ 2 the bit-stuck share tends to 1 as S grows. Large m does not imply irreducible: Christoffel words are reducible with m ≈ 0.37 S. Computed:

| S ≤ 16, all cycle-range necklaces | m=1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| reducible | 78 | 150 | 81 | 56 | 27 | 28 | 10 |
| irreducible, not stuck | 0 | 0 | 114 | 99 | 78 | 38 | 0 |
| bit-stuck | 0 | 508 | 1962 | 2668 | 1415 | 232 | 7 |

In the tight band (K maximal with $3^K<2^S$, S ≤ 22) the pattern is the same: reducible words are 21/21 at m = 1, 48/338 at m = 2 and 11/15425 at m = 5. Random words with exactly m blocks in the band at S = 2000 (2000 samples each for m = 2, 3, 5, 10, 40, 91) were all bit-stuck. At S = 200 and m = 2, 38 of 2000 were reducible.

## 2. The combined statement and its honest size

Here is what is known for a nontrivial cycle:
- (i) its word is irreducible. This is Lean, conditional on the hypothesis `RhinTwoThree`, via `no_reducible_cycle_of_rhin`.
- (ii) m ≥ 14. This is Lean and unconditional: `CycleDescents.fourteen_le_descents_of_cycle`, `MCycleWords.no_m_cycle_le_thirteen`.
- (iii) m ≥ 92. This is paper (Hercher Thm 23 with the corrigendum). It is conditional on the verified range $X_0$, uses the Simons–de Weger bound $K<1.4784\,m\delta^m$ (valid as a case assembly for m ≤ 515619, n-1c85cdb6d0) and the start $K>7\cdot10^{11}$. Larger m-bounds exist outside the ledger (for example Marshall's Lean m ≥ 112 under Barina's range, n-d74c6ea6df). We did not rebuild them.

The conjunction is strictly smaller than each part. (i) removes reducible words with m ≥ 92, such as Christoffel words. (iii) removes irreducible words with m ≤ 91, which by (D4) are almost all of them. Both removed sets have density 0 at fixed S, though. At $S=217976794617$ (tight band), the share of words with m ≤ 91 is at most $10^{-6.2\cdot10^{10}}$. The share of words that are not bit-stuck (a superset of the reducible ones) is at most $10^{-1025}$ by (F3) of n-01a5160236. The residual "irreducible, bit-stuck and m ≥ 92" therefore has share at least $1-10^{-1025}$. **This is bookkeeping and no closer to a contradiction.** The two exclusions remove disjoint thin slices of word space by unrelated mechanisms.

## 3. Methods: line (8) and Hercher are the same template

**(8_m) (Proved, paper, from Hercher's Thm 16 and Lemma 20 plus Lemma 8).** Take a nontrivial shortcut cycle with global minimum x, m blocks and $\Lambda=S\ln2-K\ln3$. Then
1. $0<\Lambda<\sum_{\text{odd } y}\frac1{3y}\le\sum_i 1/n_i\le m/x$.
2. $n_{i+1}<n_i^{\delta}$ for consecutive minima. Going around the cycle from x, and using $n_{\max}+1\ge 2^{k_{\max}}\ge 2^{K/m}$, this gives $\log_2(x+1)\ge K/(m\delta^{m-1})$.

Hence
$$\frac{K}{m\,\delta^{m-1}} < \log_2\!\Big(1+\frac m\Lambda\Big).$$
Line (8), $S/10<3\log_2S+2\log_2(1/\delta_*)$, has the same shape. A structural reason (a reducing chain, or few blocks) makes Λ exponentially small in the length, and then a linear-forms lower bound caps the length. (8_m) is stronger than (8) for m ≤ 4 and weaker for m ≥ 6. With `RhinTwoThree`, (8_m) gives the cutoffs K < 97, 395, 1090 for m = 1, 2, 3. These lie inside the landed unconditional `shortCycleCheckSmall` (S < 3515). So Rhin plus the landed finite table excludes m ≤ 3 (Computed cutoffs, paper argument). This is weaker than the unconditional Lean m ≥ 14 and is not offered as a result. At m = 91 the cutoff is $K<9.4\cdot10^{22}$, consistent with Simons–de Weger's $2.2\cdot10^{20}$ after their sharper log handling. That agreement is a sanity check of the dictionary.

**Two-block identity on actual cycles (Proved, paper; Computed exactly on every rotation and split of 187, 347, 19 (3x+5), 17 (3x−1), the trivial cycle, and 200 random rational laps: 0 failures).** For any split w = XY of a lap of $x\mapsto(3x+c)/2,\ x/2$, with s the state before X and s′ the state before Y:
$$c\,\Delta(X,Y)=D\,(s'-s),$$
and for $w=XY^n$, $c\,\Delta(X,Y)\,G(Y,n)=D\,(s'-s)$ with $G(Y,n)=D_{Y^n}/D_Y$. (It may be a reformulation of the landed `TwoBlockCoding.identity`. Here the quotient is named: it is the difference of two cut states.) Consequences:
- On splits with n = 1, $|\Delta|/D=|s'-s|/|c|$ is a nonzero integer for an integer cycle. No height bound can ever give $|\Delta'|<D$ there. This makes the obstruction of n-01a5160236 §3 exact.
- For n ≥ 2 the exclusion fires only if $|s'-s|<G(Y,n)$ up to a gcd. Combining this with Hercher's heights ($x_{\max}<(x+1)^{\delta^m}$) only constrains long periodic stretches $Y^n$. That is anton's power step (5), nothing new.

**First unsupported inequality** (for any join on irreducible words): a split $w\sim XY^n$ of an actual bit-stuck cycle word with $|s'-s|\cdot\gcd\text{-factor}<G(Y,n)$, derived from heights and m rather than from the word. Hercher's growth limits supply $x_{\max}$ bounds tower-exponential in m, far too weak.

## 4. Reuse for the Rhin-removal formalization

Hercher's Lemma 22 (smallest denominator in an open interval, via the common continued-fraction prefix) is the interval form of the best-approximation fact the sibling needs. "No $S/K\in(\delta,\delta+\eta/K)$ with K < Q" is the same as "$S-K\delta\ge\eta$ for K < Q". Two features can be borrowed:
- The inequality is **one-sided**: $2^S>3^K$ gives $S/K>\delta$. So only the convergents and intermediate fractions above δ matter. For $\delta=[1;1,1,2,2,3,1,5,2,23,2,2,1,1,55,\dots]$ these are the odd-indexed convergents and their semiconvergents, which can halve the list.
- Hercher's iteration (Thm 23: interval width, then minimal denominator, then a larger K) is the shape of a certificate. Certify rational bounds on $\log_2 3$ to ~90 bits, list $p_j/q_j$ up to $q>10^{12}$, and check each window.

His Thm 21 and Cor. 17 are not needed: the sibling's interval comes from line (8), not from $X_0$.

## 5. Controls

| cycle | S, K, m | dictionary | (8_m) with c | c dropped |
|---|---|---|---|---|
| 3x+5, min 187 | 27, 17, 6 | irreducible, bit-stuck | holds (0.28 < 9.61) | passes |
| 3x+5, min 347 | 27, 17, 7 | irreducible, bit-stuck | holds (0.15 < 9.83) | passes |
| 3x+5, min 19 | 5, 3, 1 | reducible (Steiner shape) | holds (3.00 < 5.11) | **wrongly excluded** (3.00 ≥ 2.78) |
| 3x−1, min 17 | 11, 7, 2 | irreducible, bit-stuck (so D3 needs c = 1 only for the sign of D) | holds with \|Λ\| | passes |

No combined statement here excludes 187 or 347. In their world, the ingredients specific to c = 1 are the finite table (it fails: cycles at S = 27 < 3515) and Hercher's $X_0$ (false for 3x+5). The broken input (c dropped from (8_m)) is rejected by the 19-cycle witness. The `./p controls` matrix was not run; these are manual rows 2–3 style checks.

## 6. Milestone fields

- **Exact theorem:** (D1)–(D3) and (8_m) above, plus the cut-state identity $c\,\Delta(X,Y)G(Y,n)=D(s'-s)$ (paper, computed).
- **Strongest verified input:** Lean `eight_of_reducible`, `no_reducible_cycle_of_rhin` (Rhin as hypothesis), `shortCycleCheckSmall`, `fourteen_le_descents_of_cycle`, `TwoBlockCoding.identity`.
- **First unsupported inequality:** §3, $|s'-s|<G(Y,n)$ on a split of a bit-stuck cycle word, from heights.
- **Decisive control:** 3x+5 min 19 (m = 1) kills the c-dropped (8_m). 187/347 are irreducible and bit-stuck with m = 6, 7, and stop only at the c = 1 numerical inputs.
- **What handles the complement:** nothing. Irreducible bit-stuck words with m ≥ 92 have share ≥ $1-10^{-1025}$ at the current length bound. The cycle half of the conjecture stays open.
- **Scores (0–4) for "join m-cycle bounds with return incidence":** promise 1 (a clean dictionary, no new exclusion); freedom from blockers 2; routine finish 3 for (8_m) in Lean, though low value since the ledger already has m ≥ 14 unconditionally.

**Next steps.** (1) For the Rhin-removal worker: use the one-sided (above-δ) convergent list (§4). (2) Thinking: test whether the cut-state identity with n ≥ 2 and Gu's run-growth bound $k_j\le H e^{0.32 j}$ (n-046244d718; it is not tower-exponential) bounds the periodic stretches of bit-stuck cycle words. That is the only lever this join leaves.

Connection to Collatz: dictionary and (8_m) (paper) ⇒ the reducible exclusion and the m-cycle exclusion are two cases of one template (structure ⇒ small Λ ⇒ linear-forms cutoff) ⇒ together they still leave a density-1 residual of irreducible words with m ≥ 92. No link of `noNontrivialCycle` is proved here.
