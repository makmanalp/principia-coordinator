# Le, Nguyen, Nguyen, Duong — Synchronized pairs in the Collatz map (23 Dec 2026)

Preprint, unrefereed. PDF: github.com/duyvt6663/collatz/blob/main/paper/synchronized-pairs/main.pdf
(also `preprint.pdf`/`preprint.tex`: a short separate paper, "Synchronized pairs and residue persistence").
Read: intro, §2, §3.1-3.3, §4.2, statements list, §27, §28, preprint §1. Proofs NOT verified. Repo code not run.

## Definitions
T = shortcut map. J_k(v) = number of odd inputs among the first k steps. Label λ_k(v) = (T^k v, J_k(v)); equal labels =
"synchronized" (persists). Deadline t; v marked if T^t v > 2. n_U(i) = marked v<=U with label i; C(U) = Σ n_U(i)^2
(ordered pairs, diagonal in). X = least maximiser of C(U)/U^3, C=C(X), N, M=C/N. Y=floor((3X+1)/2), Z=floor(501Y/500),
G = {v<=Y: v≡2 mod 3}, q=17/50, quota ω(B)=(|G∩B|-q|B|)_+/(1-q); weights f_k multiply down the merger tree by
ω(B)/Σω(children). R = Σ f(x)f(y) over synchronized ordered pairs of marked G-members. Correction
A_k = (1/3) Σ_{i<k, odd} 2^i/3^{J_i}.

## Main statements (as stated by the authors)
- Thm 2.1: (1-A^2/C)_+ <= 2^{-3/2} + q(3c/2)^{3/2} + (1-q)sqrt(R/C) (c=501/500; A = starts <=X with τ=t+1; pdf text
  extraction drops the root).
- **Cor 2.2:** if R <= 0.0009 C at arbitrarily large deadlines, every positive integer reaches 1. Hypothesis OPEN (Problem 10.4).
- Thm 3.1: H_μ(D|P) = log(ρ_E M) + K_E + L_E (D = signed gap/3, P = odd predecessor of the smaller, K a KL term,
  L mean of -log weights). Thm 3.2: ρ_E M e^{K+L} <= exp E log W(a); <= coth(λ/2) exp(λ/3 E A_h(a)) using
  3|D| = |A_h(a)-A_h(b)| <= A_h(a) at first meeting h.
- Thm 4.2: first-meeting bound with height and residue bias.
- Thm 15.1: LP-duality criterion for one common allocation meeting several demands. Prop 16.1: on a complete 638-element
  group, maxima 7817 and 6265 separately, 4556 jointly (computed). Thm 16.5: a saving stays positive along a sequence iff
  a fixed fraction of squared weight loses a fixed fraction.
- Thm 23.1: m <= d + pJ (two-parity-class comparison).
- **Thm 27.1:** in every block of 53 consecutive positive integers one odd-step lag k (same for all pairs) has, with
  probability > .035 (correction-weighted), either no target before H, parity disagreement, or both values grow by > 1.9.
  Uses 2^84 ≈ 3^53. Cor 27.2/27.3: disjoint growth intervals. App. A: Pr(Z>5/4) > .098 eventually.
- preprint.tex Thm (peak): for t>=10, X_t>=2^20, survival to 2t: 2m_{3/8}-(2/9)s_{3/8} > 1/M - .379116 + (2/9)(1-K) and
  10m_{17/50}-4s_{17/50} > 2/M+.168408-K; failure of either along a sequence implies the conjecture.

## Proved / conjectural / numerical
Paper proofs (unchecked by us): the above. Open: the upper bound R<=0.0009C (Problem 10.4), Conj 11.3, Problems 16.2,
18.6, 20.5, 23.5. Numerical: finite examples (t=17,X=67; t=72,X=199; the 638 group), stdlib scripts (not run).
The authors say: nothing here implies Collatz would satisfy the hypothesis.

## Lean
The paper cites no Lean. Repo has Lean (Collatz/*.lean) but, from headers sampled, none formalises this paper
(Collatz/EqualElapsedPairs.lean is a different result, "W1911", adjacent pairs along one path). Not built.

## Overlap with the project
None found for the pair-count framework or Thm 27.1 (work/sorbet353-synchpairs/MEMO.md).
