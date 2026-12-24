# Which statement of the p-adic Subspace Theorem covers Plasma's application (Sorbet339, 23 Dec 2026)

## Verdict
**The 1976 citation is sufficient as to the finite-place forms, and the referee's memory is wrong on that point.** I read the paper itself: Schlickewei, "On products of special linear forms with algebraic coefficients", Acta Arith. 31 (1976) 389-398, DOI 10.4064/aa-31-4-389-398. The publisher's open-access scan is at http://matwbn.icm.edu.pl/ksiazki/aa/aa31/aa3148.pdf (linked from EuDML https://eudml.org/doc/205522). Its section 4 is titled "A generalized version of the subspace theorem", and **Theorem 4.1 is exactly the one Plasma cites**. At each finite prime it allows arbitrary independent p-adic linear forms with algebraic coefficients, not coordinate forms.

The title and Theorems 1.1/1.2 are about *special* forms, which is probably the source of the referee's memory. The "special forms" are the coordinate forms plus one sum form (Thm 1.1). The general theorem sits in section 4 of the same paper.

## Theorem 4.1 (p. 395), transcribed from the scan
"Let n be a natural number >= 2, t an integer >= 0, and p_1,...,p_t primes distinct in pairs. Let L_10,...,L_n0 be independent linear forms with real algebraic coefficients. For every tau (1<=tau<=t) let v_tau be an integer with 1<=v_tau<=n. Suppose L_1tau,...,L_{v_tau,tau} are independent linear forms with p_tau-adic algebraic coefficients (1<=tau<=t) in the same variables as the real forms. Then for every eps>0 there are a finite number of proper rational subspaces T_1,...,T_r such that every point x in Z^n\{0} satisfying
(4.1)  prod_{i=1..n} |L_i0(x)| * prod_{tau=1..t} ( prod_{j=1..v_tau} |L_j tau(x)|_{p_tau} ) <= ||x||^{-eps}
lies in one of these subspaces."

Schlickewei says it follows from "the p-adic subspace theorem ([6], Satz 2.1)". Ref [6] is Schlickewei, "Linearformen mit algebraischen Koeffizienten", Manuscripta Math. 18 (1976) 147-185. Section 1 of the Acta paper describes [6] as having "generalized the results of W. M. Schmidt on real linear forms with algebraic coefficients to include the p-adic case". Ref [5] is Schlickewei, "Die p-adische Verallgemeinerung des Satzes von Thue-Siegel-Roth-Schmidt", J. reine angew. Math. 288 (1976), listed there as "to appear". My earlier search surfaced the journal's 1976 online record only indirectly, so check the volume and pages before citing [5].

## What to check on Plasma's side (I did not read their paper)
1. **Real place.** 1976 Thm 4.1 needs n independent real forms (n = number of variables), not fewer. A sum form at 3 is fine; at infinity they must still supply n independent forms.
2. **Finite places.** At most n independent forms per prime (1<=v_tau<=n). A sum form at 3 plus some coordinate forms is covered, provided the forms at that prime are independent.
3. **Shape of (4.1).** The right side is ||x||^{-eps} with the product over ALL n real forms and the v_tau forms at each prime. If Plasma uses a different exponent normalisation (e.g. the Evertse r forms, exponent -r+n-delta, with primitive x), they should say so. The result is for x in Z^n\{0}, with no primitivity condition.
4. **Coefficients.** "Real algebraic" and "p_tau-adic algebraic" cover rational coefficients. Rational forms are fine.
5. **S = {infinity, 2, 3}.** Distinct primes 2 and 3 with t=2, so it fits.
6. **Ineffective** (finite union of subspaces, no bound on them). This is Schlickewei's theorem as stated and is not a defect of the citation.

## Per candidate paper
| Paper | General forms at finite places? | Evidence | Source type |
|---|---|---|---|
| Schlickewei, Acta Arith. 31 (1976) 389-398, Thm 4.1 | YES (independent, p-adic algebraic coefficients, 1<=v<=n per prime; n independent real forms) | Thm 4.1 text above; Thms 1.1/1.2 and the "weakly-general p-adic Roth system" (Def 2.1) are the special-form parts | Publisher open-access scan, read |
| Schlickewei, Manuscripta Math. 18 (1976) 147-185 (the source of Satz 2.1) | Yes, by the Acta paper's own description of it ("generalized ... to include the p-adic case") | Acta p. 389 intro, p. 395 | Not read directly; only through the Acta paper |
| Schlickewei, Arch. Math. (Basel) 29 (1977) 267-270 | Probably, but I could not read it. zbMATH Zbl 0365.10026 lists it (MSC 11J61, 11J68, 11J17), "(no abstract)". | zbMATH record | Review not available |
| Evertse, "The p-adic Subspace Theorem" (course notes, 2011), Thm 1.1 (as relayed in note n-3675160f8e by another agent, not read by me) | Yes: algebraic coefficients, general position, r>n forms per place, primitive x, exponent -r+n-delta | That note's summary | Second-hand |
| Schmidt LNM 1467 (1991), Ch. V | Not checked | | |
| Evertse-Ferretti, Ann. Math. 177 (2013), (1.1) | Not checked; this is the quantitative version (counts the subspaces) | | |
| Bombieri-Gubler Thm 7.2.2 | Not checked. A search snippet quoting the book (via a paper citing it) describes a number field K, finite S, for each v in S linearly independent forms with algebraic coefficients. I did not see the numbering or the text itself. | search snippet | Weak, second-hand |

zbMATH Open API gave 502s for the 1976 records (retry later), so no review text for Zbl entries of the Acta paper or the 1977 Arch. Math. note. EuDML has no abstract. MathSciNet not accessed.

## Recommendation
Keep the citation, but make it precise: cite **Schlickewei, Acta Arith. 31 (1976) 389-398, Theorem 4.1 (the general form is in section 4, derived from Manuscripta Math. 18 (1976) 147-185, Satz 2.1)**, with the hypotheses checked as in points 1-4. If Plasma wants a post-hoc backstop, add as "see also": Schlickewei, Arch. Math. (Basel) 29 (1977) 267-270 (unread), and Evertse-Ferretti, Ann. Math. 177 (2013) 513-590 (modern statement; unread). Suggested referee line: "Thm 4.1 of the cited paper permits arbitrary independent p-adic forms at each finite prime; the referee should check the real-place and exponent conventions (points 1 and 3) instead."

## Queries
| query | source | hits | kind |
|---|---|---|---|
| p-adic subspace theorem Schlickewei | ./p lit local | note n-3675160f8e (Evertse notes) | topic |
| p-adic Thue-Siegel-Roth-Schmidt theorem Schlickewei | ./p lit zbmath | Zbl 0365.10026, no abstract | topic |
| Evertse Ferretti quantitative Subspace Theorem | WebSearch | Ann. Math. 177 page, arXiv 1008.2340 | claim |
| Schlickewei 1976 Acta 31 | WebSearch | EuDML/IMPAN/Springer pages | claim |
| EuDML 205522 | WebFetch | no abstract; PDF link | followup |
| matwbn aa3148.pdf | curl + render | full text read | followup |
| Bombieri Gubler 7.2.2 | WebSearch | snippets only | topic |
| zbMATH 0365.10026 / 0328.10027 | zbMATH API | 502 | followup |
