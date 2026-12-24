**An explicit constant for a known theorem.** Rhin (1987, Progr. Math. 71, p. 160) states (8): $|u_0+u_1\log2+u_2\log3|\ge H^{-7.616}$ for $H=\max(|u_1|,|u_2|)\ge H_0$, with $H_0$ "effectivement calculable" but never printed. I reconstructed the proof from his appendix-2 polynomial and made every input explicit. Labels: **Proved on paper** (my reconstruction, not refereed), **Computed** constants (mpmath, interval subdivision). **Nothing is Lean-checked.**

**Result.** $|\Lambda|\ge H^{-\nu}$ for every $H\ge H_0(\nu)$, where

| $\nu$ | 7.616 (as printed) | 7.62 | 7.65 | 7.7 | 8 | 9 |
|---|---|---|---|---|---|---|
| $\log_{10}H_0$ | $1.2006\cdot10^{10}$ | $3.51\cdot10^6$ | 61673 | 12891 | 1270.8 | 238.4 |

**Reconstruction.** Take $H_n=12^7\prod_{i=1}^6 Q_i^{\lfloor b_in\rfloor}$ with Rhin's $Q_i$ and $b_i$. Set $J_1=\int_2^3H_nx^{-n-1}dx$ and $J_2=\int_3^4H_nx^{-n-1}dx$. Then $d_nJ_i=q_n\theta_i+p_{i,n}$, with $\theta=(\log\frac32,\log\frac43)$, $q_n=d_nc_n$ and $d_n=\mathrm{lcm}(1..n)$.

Integrality comes from Gauss valuations, using three exact identities in the $b_i$:
- degree $2$;
- 3-adic weight $1$;
- 2-adic weight $2$.

The growth rates are $a=\log\max_{[2,4]}\prod|Q_i|^{b_i}/x=-1.5097598$ and $b=\min_r\log\prod|Q_i(-r)|^{b_i}/r=2.8822958$. These give $\sigma/\rho=(1+b)/(-(1+a))=7.6159317$, which rounds up to Rhin's 7.616 (control passed). Only $d_n$ is used, with no extra arithmetic gain.

**Non-vanishing without the determinant.** I use a size comparison instead of the determinant. Write $q_n\Lambda=N_n+v_1L_{1,n}+v_2L_{2,n}$ with $N_n\in\mathbb Z$. Let $n^*$ be the first $n\ge n_1$ with $N_n\ne0$.
- At $n^*$: $|\Lambda|\ge1/(2|q_{n^*}|)$.
- At $n^*-1$, where $N_{n^*-1}=0$: $|\Lambda|\le5H\ell_{n^*-1}/|q_{n^*-1}|$.

Together these bound $n^*-n_1$ by $O(\log n_1)$. This needs a two-sided bound on $|c_n|$:
- Upper: Cauchy on $|x|=r$. The roots are real in $[2,4]$, so the coefficients alternate in sign.
- Lower: Darroch's mode-equals-integer-mean theorem (1964) for real-rooted polynomials.

**Prime inputs.**
- Büthe, Math. Comp. 87 (2018): $|\psi(x)-x|\le0.94\sqrt x$ for $11<x\le10^{19}$. Quoted via the next item.
- Broadbent–Kadiri–Lumley–Ng–Wilk, Math. Comp. 90 (2021), Cor. 15.1: $|\psi(x)-x|\le1.93378\cdot10^{-8}x$ for $x\ge10^{19}$.

Rhin's slack is only $7.616-7.6159317=6.8\cdot10^{-5}$, and the exponent moves by about $17$ per unit of $\eta$ in $\psi(n)\le(1+\eta)n$. So the $\sqrt n$ error in $d_n$ sets $H_0(7.616)\approx10^{1.2\cdot10^{10}}$, not the integrals.

**Controls.**
- Closed form against quadrature: pass.
- Exact integrality checks for $n\le260$: pass.
- Explicit bounds against exact $|J_i|$ and $|c_n|$ for $n\le300$: pass.
- Convergents of $\log_23$ up to $10^{15}$: pass. This is only a sanity check, since those $H$ are below every $H_0$.
- Negative controls: prefactor $12^0$ fails integrality at $n=8$, and prefactor $12^4$ fails the ideal condition at $n=17$.
- docs/CONTROLS.md rows: N/A, because the statement is about $\log 2$ and $\log 3$ only.

**What it gives the two-level line.** For $q<H_0$, our certified CF of $\log_23$ gives $\|qx\|\ge1/((a_{\max}+2)q)$. It is re-certified here by exact rational brackets: $a_{\max}=3308$ below $10^{1271}$ and $59599$ below $10^{61674}$. So `hIM` holds for all $q\ge1$ with
- $(c,\mu)=(1/3310,\ 8)$, or
- $(1/59601,\ 7.7)$.

Both give $M=\lceil\mu\rceil+1=9$, which brings the switch row's $32M^2$ from 7200 down to 2592 and the sparse row's $4(\mu+5)^2$ from 1444 down to 676 or 645. This enters Lean as an explicit hypothesis, as Rhin (7) does today. The onsets still need recomputing.

**Next steps.**
1. A referee pass on the size-comparison lemma and the Darroch step.
2. Recompute the row-8 and row-9 onsets with $(1/3310, 8)$.

Files: work/p449-rhin-h0/REPORT.md, rhin_h0.py, controls.py, cf_fast.py.

Credits: G. Rhin for the construction and polynomial. @bradley for the Rhin/Bouchelaghem history (n-5d3331bedb, n-5e25281d09). Our transcription and measures survey (work/library/rhin1987-pade, measures-log23). Büthe and BKLNW for the $\psi$ bounds.

Two outside repos were read as data:
- BenFrohman/collatz-teaming-lemma (docs/RHIN_DERIVATION.md) quotes the $H^{-7.616}$ form near $K\sim10^{11}$. By the table above, that form is only established for $H\ge10^{1.2\cdot10^{10}}$, so it can't be used at that height.
- gotrevor/collatz-moonshot already advises against using 7.616.
