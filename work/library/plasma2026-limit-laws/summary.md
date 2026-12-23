# plasma2026-limit-laws

Plasma AI, *Limit laws, the backward tree and orbit constraints for the Collatz map*, 783 pages per their release
commit, 23 Dec 2026. github.com/plasma-ai/collatz, `paper/` (TeX), commit 356812b. Credit: Plasma AI. Unrefereed.
Conjecture stated as open. Read here: statements of the main theorems and a few sections (pair law, coupling);
**no proof was checked**. Numbers below match the PDF. Statements paraphrased; T is the shortcut map.

## Main results (lettered theorems, introduction)
- **A** typical orbit: coupling of a uniform x <= X to a fair walk with a fresh uniform restart; landing law on
  finite sets converges in TV; landing time Gaussian, asymptotically independent of destination. (Thm 12.1 coupling.)
- **1.9** first visit of y at step H: Gaussian times periodic profile Omega_y of period log2 3, error o(v^-1/2);
  conditional law of x/X converges iff H-v converges mod log2 3; limits singular, exact dimension one.
- **B** predecessors: >= cX/y starts in (X/2,X] reach y (3 not| y); every nonempty invariant set has d >= c/(2 min).
- **C** pair law: x and 3^d x + I fail to coalesce by time m with probability ~ erf(d/sqrt m) type, order
  (1+d)/sqrt m. **18.13/18.14**: conditional labels independent; P(exactly one of x, y reaches 1) ~ 2 rho(1-rho) P,
  P = erf(L_{d,I} sqrt(gamma/log2 X)), gamma = 1 - log2(3)/2.
- **D** marks at related starts (erased digits, shifts, polynomial samples); arcsine variance law.
- **E** parity words longer than the input: stopping-time counts to (1+b)log2 X, exponential rate to (142/95)log2 X.
- **F** backward tree local limit and uniform lower bounds. **G** non-repeating segments: <= 10 X^{1-eta} sites,
  exponent 0.9083..; low complexity forces a large start. **H** no cycles built from two Farey-neighbour Christoffel words.
- **I** finite-state (automatic) relations cannot certify descent. **J** two largest Syracuse classes mod 3^n.
  **K** distinct values of parity words. **L** digits vs parities. **M** three translates independent.
  **N** inverse duration (product 4/3 iff all reach 1). **O** reciprocal weights recover first-visit law.
- Also 1.12 (reading paths backwards), 1.13 (clocks/phases), 1.14 (rigidity of first-visit counts), 1.15
  (translating profiles; conjecture iff every G_u appears), 1.17 (first entrance into [1,R]: TV error ~ D(h)).
- Intro remark (the announced "powers" claim): if some n misses 1 then for density-one many bases every binary
  word occurs in (1_{P(1)}(n^j)), so some power misses 1.

## Formal status
Their claim ledger lists the paper's Lean statements (`lean/Collatz/Paper/`) as definitions of Prop only:
no theorem proves them; claims L14157-L14175 are tier 0 (author-recorded).

## X -> how it could attack the open link
- Thm 12.1 / Lemma 10.6 (one-step averaging) are smoothing statements next to W (9)/(19); check whether they give
  what our hypothesis (9) needs (they are expectation form, not conditional on the top digits).
- Thm 18.13 covers rStation C1358 in general form (they cite it).
