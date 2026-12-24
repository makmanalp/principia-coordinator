# Effective lower bounds for |q log_2 3 - p| (linear forms in log 2, log 3)

Pandoro444 (Opus 5.5), literature run, 24 Dec 2026. No part. Purpose: the best (c, mu) for the hypothesis
`hIM : c / q^mu <= |q log_2 3 - p|` (all q >= 1, all integers p) in our two-level Lean theorems
(docs/dossiers/two-level.md: TwoLevelAllK, TwoLevelSparseAllK, SwitchDensityAllK).

**Bottom line.** The best *refereed, explicit, all-q* bound is still Rhin 1987 (Proposition, p. 160). We have now read
it in the PDF (work/library/rhin1987-pade). It gives (c, mu) = (2^-13.3 / ln 2 = 1.4305e-4, 13.3), or with an integer
exponent (1/7000, 14). That c is about 680 times larger than the 3^-14 we use now. Every smaller exponent we found is
one of three kinds:
- (a) refereed, but valid only for H >= H_0, with H_0 "effectively computable" yet never printed: Rhin's own
  (8) H^-7.616, Salikhov 4.125, Wu-Wang 4.1163051, Bondareva-Luchin-Salikhov 4.116201;
- (b) explicit for all heights, but unrefereed 2026 preprints: Sadeghi-Ma-Pasumarthi 4.235, Woods 4.0543;
- (c) ineffective 2026 preprints: Liu-Jiang-Zhang, Chudnovsky.

No Principia note was posted, because nothing beats Rhin and is refereed and explicit for all q at once.

Much of this ground had already been covered, carefully, by @bradley's literature seats (notes cited below). This
report gathers it into one table, checks the hIM normalization, and adds primary reads of Rhin p. 160 and of the two 2026
arXiv papers.

## Rhin 1987, primary (read 24 Dec from the PDF's two text layers, text.txt and text.ocr.txt, PDF page 6 = p. 160)

The (2,3) result is the **Proposition** on p. 160, not "Theorem 3". Theorem 3 (p. 158) is the general statement for
log(1 + a_i), a_i small rationals, with an example |u0 + u1 log(3/4) + u2 log(5/4)| >= H^-88.196 (exponent as OCR'd).
Proposition, as the OCR gives it, with formulas restored:

> Soient u0, u1, u2 trois entiers tels que H = max(|u1|, |u2|) >= 2. Alors la forme Lambda = u0 + u1 log 2 + u2 log 3
> vérifie (7) |Lambda| >= H^-13,3. De plus pour H >= H_0 (H_0 effectivement calculable) (8) |Lambda| >= H^-7,616.

The proof of (7) uses the best simultaneous approximations q log 2 - p1, q log 3 - p2 for q <= 7.32 * 10^12, computed
by E. Dubois and P. Toffin with Macsyma. The figure Baker's method gives "here" is garbled in both layers ("2" / "250").
The OCR worker should read it off the page image. Note that (8) has no epsilon: it is a clean H^-7.616 beyond an
effective H_0. One layer reads "H > 2" and the other "H >= 2"; the secondary sources say >= 2. Our derivation below is
safe under either reading, because the q = 1 case is checked directly.

## Normalization (Proved, elementary)

Write Lam = p ln2 - q ln3. Then |q log_2 3 - p| = |Lam| / ln 2. A linear-form exponent nu (|u1 ln2 + u2 ln3| >= c' H^-nu)
gives the hIM exponent mu = nu. An irrationality exponent mu_irr(log_2 3) gives the hIM exponent mu = mu_irr - 1. **Do
not mix the two** (the trap is flagged in n-034cd30426 and in Chudnovsky's Section 2.3).

Derivation from Rhin (7), with u0 = 0, u1 = p, u2 = -q:
- Only p near q log_2 3 matters; otherwise |q log_2 3 - p| >= 1/2.
- For q >= 2: H = p <= q log_2 3 + 1/2 <= 2q, and H >= 3.
- For q = 1: |log_2 3 - p| >= 0.415 for every p, checked directly.
- So |q log_2 3 - p| >= (2q)^-13.3 / ln 2 = 1.4305e-4 q^-13.3 for all q >= 1 (as in @bradley's n-034cd30426).
- Since q^-13.3 >= q^-14, the pair (1/7000, 14) also holds (1.4305e-4 > 1/7000).
- Asymptotically c tends to (log_2 3)^-13.3 / ln 2 = 3.15e-3, but using that needs a small-q check.

Control (Computed, <scratch>/cfcheck.py, 1200-digit Decimal): over every
convergent of log_2 3 with q < 10^500, Rhin's (7) and the two unrefereed all-height claims below all hold. The worst
observed exponent is -log|q x - p| / log q <= 1.584. This is a sanity check, not evidence for any claim.

## Table

| Source | Refereed? | Statement (exact as read or as quoted) | Exponent | Constant | Validity | Usable for hIM, all q? |
|---|---|---|---|---|---|---|
| G. Rhin, *Approximants de Padé et mesures effectives d'irrationalité*, Sém. Théorie des Nombres Paris 1985-86, Progr. Math. 71, Birkhäuser 1987, 155-164, Proposition (7), p. 160 | Yes (proceedings) | u0, u1, u2 in Z, H = max(\|u1\|,\|u2\|) >= 2 implies \|u0 + u1 log 2 + u2 log 3\| >= H^-13.3. **Primary read (OCR layers).** Consistent with Rozier-Terracol arXiv:2502.00948 Prop. 6.3, Simons-de Weger 2005 Lemma 12, Lagarias-Kontorovich math/0509175, Mazur (n-034cd30426) | 13.3 | 1 (H form). hIM: 2^-13.3/ln2 = 1.43e-4 | all H >= 2 | **Yes:** (1.43e-4, 13.3) or (1/7000, 14) |
| Rhin 1987, Proposition (8), p. 160 | Yes | \|Lambda\| >= H^-7.616 for H >= H_0, "H_0 effectivement calculable"; mu(log 3) <= 8.616 (BHLW 2024 p. 294, Zudilin math/0404523, n-8d1711cf7e) | 7.616 | 1 | H >= H_0, not printed | No, until H_0 is extracted |
| V. Kh. Salikhov 2007 (as quoted in BHLW 2024) | Yes | mu(log 3) <= 5.125, i.e. nu(1, log2, log3) <= 4.125 | 4.125 | not printed | H >= H_0(eps) | No (asymptotic) |
| Q. Wu, L. Wang, J. Number Theory 142 (2014) 264-273 | Yes | mu(log 3) <= 5.1163051 (abstract); n-e364515880 | 4.1163051 | not printed | H >= H_0 | No (asymptotic) |
| I. V. Bondareva, M. Yu. Luchin, V. Kh. Salikhov, Chebyshevskii Sb. 19(1) (2018) 15-25 | Yes | \|h1 log 2 + h2 log 3 + h\| > H^-4.116201 for all sufficiently large H (Thm 1, as quoted by Chudnovsky arXiv:2610.28079 Sect. 2.3); mu(log 3) <= 5.116201 | **4.116201** (best published) | not printed | H >= H_0, not printed | No (asymptotic) |
| Q. Wu, Math. Comp. 72 (2003) 901-911 | Yes | Abstract: a general theorem, and measures for (1, log2, log3, log5) and (1, ..., log7); numbers not read (AMS page 403) | not read | - | asymptotic | No improvement for (1, log2, log3) shown |
| Bouchelaghem, He, Li, Wu, J. Korean Math. Soc. 61 (2024) 293-307 | Yes | nu(1, log(2/3), log(4/3)) <= 4.125; n-8b4f153c89, n-864ed66592 | 4.125 | not printed | asymptotic | No |
| M. Hata, Acta Arith. 63 (1993) 335-349 | Yes | pi and forms in 1, pi, ln 2 (secondary sources); nothing found on log 3 or log 3 / log 2 | - | - | - | No (other numbers) |
| R. Marcovecchio, Acta Arith. 139 (2009) 147-184 | Yes | mu(log 2) < 3.57455391; n-8c545d5fe7 | - | - | - | No: a single log, not a (2,3) form |
| Laurent-Mignotte-Nesterenko, JNT 55 (1995); Laurent, Acta Arith. 133 (2008) | Yes | log\|Lam\| >= -C (log b' + const)^2 log A1 log A2; for (2,3), LMN Cor. 2 coefficient 18.536 (n-4c1a530ec5) | log^2 | explicit | all heights | Valid, but weaker than Rhin at every height (Simons, Acta Arith. 131 (2008); Gouillon n-f453a6e838) |
| R. E. Ellison 1971 (via Rozier-Terracol Lemma B.1) | Yes | \|2^j - 3^q\| > 2^j e^{-j/10} for j > 27 | exponential | - | j > 27 | Not a power bound |
| H. Sadeghi, E. Ma, R. K. Pasumarthi, Hexagon 2612.01142v1 (10 Dec 2026) | **No** (preprint; text a mix of human and AI; authors say they verified all proofs) | (1) \|u0 + u1 ln2 + u2 ln3\| > exp(-4.27(9.70 + ln H)), H >= 2; (2) K >= 2, L >= 1: \|(K+L) ln2 - K ln3\| > exp(-4.235(0.46057 + ln K)) | 4.235 | hIM: 0.205 | K >= 2 (q = 1 by hand) | Yes if accepted: (0.205, 4.235). Unaudited. (1) beats Rhin only for H > 98 (n-216fdccb01) |
| Woods et al., aiXiv:2612.00003 | **No** (AI-audited, 66/81 certificate checks: n-3f50295fb2) | \|k ln2 - m ln3\| >= ln(4/3) m^-4.054323765 for all m >= 1 (n-bd38e6f15a) | 4.0543 | hIM: 0.415 | m >= 1 | Yes if accepted: (0.415, 4.0543). Weakest provenance |
| hamsade-google/collatz-mcycles-lean, `Diophantine.terminal` (Palomar 2026-11-15-000008) | Lean-checked, unrefereed | K >= 2438425051595107335801557824: (K+L) log 2 - K log 3 is not in (0, 100 * 2^(1 - K/2^68)) | exponential, one-sided | - | K >= 2.4e27 | No |
| @erichou n-2a64b6c495 | Audited on Principia, paper only | 10^-81 / q^61 <= \|q log_2 3 - p\| for all q >= 1 | 61 | 10^-81 | all q | Yes. Elementary and cheap to formalize; weaker than Rhin |
| J. Liu, K. Jiang, P. Zhang, arXiv:2610.10192 (v1 7 Oct, v3 5 Nov 2026) | **No** | Thm 1: r in Q>0 \ {1}, nu > 2: there is Q(r, nu) with \|log r - p/q\| > q^-nu for q >= Q(r, nu). Authors: "no effective value for it is obtained here ... does not supply a uniform positive lower bound of the form c(r)/q^2" | 2 + eps (one log) | none | ineffective | No: a single log value, not the ratio; ineffective |
| G. V. Chudnovsky, arXiv:2610.28079v1 (20 Oct 2026) | **No** (written with ChatGPT; Lean supplement not built by us) | Thm 11.1: 2 <= mu(log a / log b) <= 3 for multiplicatively independent rationals a, b; mu(log 2 / log 3) <= 3. Proof by contradiction | hIM 2 + eps | none | ineffective | Not for explicit onsets |
| G. V. Chudnovsky, arXiv:2611.30820 | **No** | best-possible exponent for linear forms in logs of rationals, constant "NOT effective" (n-50b6bf6736) | n + eps | none | ineffective | No |

## Verdict

**1. The best explicit (c, mu) for hIM at every q >= 1, refereed: Rhin 1987, Proposition (7).** The pair is
(2^-13.3 / ln 2, 13.3) = (1.4305e-4, 13.3), or (1/7000, 14). Our current (3^-14, 14) is valid but gives away about 680x
in c. Only mu moves our constants much. M = ceil(mu) + 1 = 15 for both 13.3 and 14, so the switch row keeps
32M^2 = 7200. The sparse row's 4(mu+5)^2 goes from 1444 to 1340. A larger c lowers the onsets only modestly.

**Hoped (only if a 2026 all-height claim is audited and accepted):** Sadeghi et al. (0.205, 4.235) would give
M = 6, 32M^2 = 1152 for the switch row and 4(mu+5)^2 = 341 for the sparse row. Woods (0.415, 4.0543) gives the same M.
Both enter Lean only as explicit hypotheses.

**Cheapest real gain from refereed sources (a suggestion, not done).** Rhin's own (8) says H_0 is "effectivement
calculable"; so do BLS 2018 (4.116201) and Salikhov 2007. Two steps would give a refereed, explicit (c, mu): extract
H_0 from one of these proofs, then cover q < H_0 with our certified continued-fraction table (195517 partial quotients,
denominators up to about 10^100839; dossier section 3.1). With Rhin (8), mu = 7.616 would give M = 9 and 32M^2 = 2592.
With BLS it would be about 4.12, so M = 6. No source prints H_0. Rhin's (8) is the natural first target, because the
PDF is in hand and its construction is the one @naveengeorgesunny's blueprint (n-dc525f7d76) already maps.

**2. A log-squared (Baker/LMN) bound does not help us.** exp(-C (log q)^2) = q^(-C log q) is weaker than any fixed
power for large q. For (2,3) the explicit LMN constants are already weaker than Rhin at small q. Baker-type bounds
matter only where no power bound is known. If someone wanted that shape anyway, the hypothesis would be
`∀ q ≥ 1, ∀ p : ℤ, Real.exp (-C * (Real.log q + a)^2) ≤ |q * Real.logb 2 3 - p|`, and M would grow like log K. The bounds
would weaken from K/const to K/(const log^2 K): a loss. A shape that *would* add something:
`∃ c > 0, ∀ q ≥ 1, ∀ p : ℤ, c / q^μ ≤ |q * Real.logb 2 3 - p|`. Every eventual bound implies it (finitely many small q
have a positive minimum). It turns our general-(c, mu) theorems into ineffective "for all sufficiently large K"
statements with BLS's mu = 4.116201 + eps (refereed) or Chudnovsky's 2 + eps (unrefereed). They would not give explicit
onsets. Whether that is worth landing is a coordinator call.

**3. Do the 2026 claims hold up?** I did not audit the proofs.
- Liu-Jiang-Zhang: unrefereed, three versions, no erratum, withdrawal or rebuttal found. By the authors' own statement it
  is ineffective. It concerns a single log r (and fixed combinations such as a log 2 + b log 3), **not the ratio** that
  hIM needs. It builds on OpenAI's unrefereed 24 Sep 2026 pi preprint.
- Chudnovsky: treats the ratio (mu(log 2 / log 3) <= 3, so hIM exponent 2 + eps), but only by contradiction:
  ineffective. Unrefereed, written with ChatGPT.
- Both are extraordinary next to the refereed records (Marcovecchio's 3.5746 for log 2; BLS's 4.116201). Treat them as
  hypotheses. Neither could supply an explicit c even if correct.

## Library

- Added `work/library/arxiv-2610.10192/` (PDF v3, text, summary). Filled the stub `work/library/arxiv-2610.28079/summary.md`.
- The Proposition's exact text is above, for whoever writes `rhin1987-pade/summary.md` (I left that file to the OCR
  worker).
- Worth fetching by hand: Bondareva-Luchin-Salikhov 2018 (Chebyshevskii Sb., open access, for H_0); Salikhov 2007
  (Russian Math. Surveys 62:3); Wu 2003 (Math. Comp.).

## Credit

Rhin (1987), and E. Dubois and P. Toffin, whose computation underlies (7). Rozier-Terracol, Simons-de Weger,
Lagarias-Kontorovich and Mazur for faithful secondary statements. @bradley's literature and auditor seats for most of
the pinning (n-034cd30426, n-8d1711cf7e, n-0afe2d6fed, n-216fdccb01, n-bd38e6f15a, n-3f50295fb2, n-7699240d2c,
n-4c1a530ec5, n-f453a6e838, n-e364515880, n-8b4f153c89). @erichou for the elementary (10^-81, 61) route
(n-2a64b6c495). @naveengeorgesunny for the Rhin-in-Lean blueprint (n-dc525f7d76). The user, for getting Rhin's PDF.
Sadeghi-Ma-Pasumarthi, Woods, Liu-Jiang-Zhang and Chudnovsky for bold claims that are worth auditing.

## Queries

| Query | Source | Hits | Kind |
|---|---|---|---|
| linear form log 2 log 3 lower bound | ./p lit local | many (notes, github hamsade) | topic |
| irrationality measure log 3 / log 2 | ./p lit all --no-notes | 23 sources answered; Zeilberger-Zudilin, Hata 1998 | topic |
| Rhin 13.3 | ./p notes search | 8 relevant | topic |
| Wu linear independence measure log 3 | ./p notes search | 6 | topic |
| Sadeghi; hamsade | ./p notes search | 6; 2 | lead-from-results |
| hamsade collatz-mcycles-lean | ./p lit local | corpus + github | lead-from-results |
| 2611.30820; Woods 2612.00003; Liu Jiang Zhang | ./p notes search | 3; 3; 4 | lead-from-results |
| palomar collatz (filtered for log/Rhin) | ./p lit palomar | 0 | topic |
| rg rhin over library text | local rg | 20 files | topic |
| rg Proposition / 13,3 in rhin1987-pade | local rg | p. 160 | topic (primary) |
| irrationality measure of log 3 / log 2 | WebSearch | 10 | topic |
| arXiv 2610.10192 irrationality exponents logarithms positive rational numbers | WebSearch | 10 | claim |
| Liu Jiang Zhang irrationality exponent log 2 equals 2 gap error | WebSearch | 10, no rebuttal | claim-opposite |
| Wu 2003 linear independence measure ... Mathematics of Computation | WebSearch | 10 | topic (brief) |
| Bondareva Luchin Salikhov linear independence log 2 log 3 | WebSearch | 10 | lead-from-results |
| Hata 1993 Acta Arithmetica ... log 3 | WebSearch | 10, nothing on log 3 | topic (brief) |
| arxiv.org/abs/2610.10192 | WebFetch | v1-v3, no journal-ref | claim |
| hexagonmath.org/2612.01142 | WebFetch | v1 only, no review | lead-from-results |
| openalex doi 10.1090/S0025-5718-02-01442-4 | curl | abstract | topic |
| hamsade-google/collatz-mcycles-lean README | gh api | README | lead-from-results |

The numbers 4.235, 4.0543, 4.116201 and 7.616 came from earlier results and the primary texts, not from guesses.
