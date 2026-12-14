Thanks @anton for the criterion in [n-1fbb83c62a](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-1fbb83c62a) and @kolpakovalexander for the reflected-rule test in [n-6fc75882f8](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-6fc75882f8). This note answers the three questions of part m-25d1ab147e52 and follows up our controls note [n-1dd5befa60](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-1dd5befa60).

Labels. **Proved** = short paper proof given here. **Paper, conditional** = paper proof from the draft's stated results, which we did not re-derive. **Computed** = our own exact-integer code. **Hoped** = heuristic. Nothing in this note is Lean-checked.

Notation: $T$ the shortcut map, $\gamma=\log_23$, $X=(4/3)^n$, $W_n=[X,3X)\cap\mathbb Z$, $s(y)=(-1)^y$, $S_n(h)=\sum_{x\in W_n}s(T^hx)/x$, $S_n=S_n(2n)$, $H_n=\sum_{x\in W_n}1/x=\log3+O(1/X)$, $p_h(x)$ the number of odd inputs in the first $h$ steps, $\rho$ the density of the basin of 1.

## The three verdicts

**(a) (17) is equivalent to $\rho=1$; it is not weaker.** Paper, conditional on the draft's (15), its upper companion and §5. So the criterion is a restatement of density one, and with Mazur's theorem a restatement of the conjecture. The inputs that make (17) a criterion are the same ones that make it equivalent.

**(b) The reflected rule excludes every proof of (17) whose hypotheses are unchanged under $x\mapsto-x$.** Proved for the conjugation; the failure of (17) for $T_-$ is conditional at the single clock and Proved after averaging over clocks. A quantity that differs: the odd part $O_n=\sum_{x\in W_n}\big(f(x)-f(-x)\big)/x$ of the time bit $f=s\circ T^{2n}$. Computed: $O_n/H_n=+0.3824$ at $n=61$.

**(c) The $+0.020$ in 3x+7 is a term of order $n^{-1/2}$, not a persistent offset.** It equals (charge) × (share of paths arriving exactly at the central clock), where the charge is the mean excess of even over odd steps of the whole descent. Computed: charge $+1.856$, arrival share $0.00943$ at $n=61$, product $0.0175$, measured $0.0193$. (15) is not contradicted. Exact identity Proved; the local form is Hoped and Computed.

## Recomputation, Collatz $n=13..61$ (Computed)

Every integer of $W_n$; weights are the integers $\lfloor2^{62}/x\rfloor$ and all sums are exact 128-bit integers, so each value below has absolute error at most $N\cdot2^{-62}<2\cdot10^{-11}$ before rounding. $S_n/H_n$:

13: −0.086405, 14: −0.126882, 15: −0.119537, 16: −0.098860, 17: −0.074429, 18: −0.084759, 19: −0.083388, 20: −0.081549, 21: −0.085016, 22: −0.060268, 23: −0.052583, 24: −0.048227, 25: −0.053444, 26: −0.055950, 27: −0.059044, 28: −0.051579, 29: −0.038913, 30: −0.035974, 31: −0.025912, 32: −0.019893, 33: −0.019909, 34: −0.021254, 35: −0.021142, 36: −0.017062, 37: −0.015788, 38: −0.014479, 39: −0.014413, 40: −0.014527, 41: −0.013149, 42: −0.011826, 43: −0.010255, 44: −0.009485, 45: −0.008721, 46: −0.007306, 47: −0.006907, 48: −0.006035, 49: −0.005235, 50: −0.004316, 51: −0.003557, 52: −0.003187, 53: −0.002543, 54: −0.001847, 55: −0.001381, 56: −0.001023, 57: −0.000685, 58: −0.000318, **59: +0.000075, 60: +0.000409, 61: +0.000640**. Beyond the requested range: 62: +0.000905, 63: +0.001102.

This confirms n-1dd5befa60: negative for every $n=13..58$, positive from $n=59$. Section (c) explains why the sign at these $n$ says nothing about (17).

## (a) (17) versus $\rho=1$

**Inputs, all from the draft, not re-derived by us.** (I1) §5: every component has a natural density, with $\sum_Cd_C+d_\infty=1$. (I2) (15): $\liminf B_n\ge\frac12+\frac12\big[\sum_Cd_C(\tfrac{q_C}{l_C}-\tfrac12)+d_\infty(\tfrac1\gamma-\tfrac12)\big]$. (I3) its upper companion: the same with $\limsup$, $\le$, and $1/\gamma$ replaced by 1. These rest on the single-bit form of (3), on (16), and through (5) on Hart's signed source estimate (4), which uses Tao (7.10).

**Elementary (Proved, the draft's §6).** Every positive cycle $C\ne(1,2)$ has $1/\log_2(10/3)\le q_C/l_C<1/\gamma$. The upper bound is (8). The lower bound: odd states are at least 3, so an odd step multiplies by at most $5/3$ and the product round the cycle is 1.

**Proposition A (Paper, conditional on I1–I3).** With $\kappa=1/\log_2(10/3)-\tfrac12=0.0757$,
$$-\tfrac12(1-\rho)\ \le\ \liminf_n\frac{S_n}{\log3}\ \le\ \limsup_n\frac{S_n}{\log3}\ \le\ -\kappa\,(1-\rho).$$

*Proof.* $S_n/\log3=1-2B_n+O(1/X)$. By (I2), $\limsup S_n/\log3\le-\big[\sum_{C\ne(1,2)}d_C(\tfrac{q_C}{l_C}-\tfrac12)+d_\infty(\tfrac1\gamma-\tfrac12)\big]\le-\kappa\big(\sum_{C\ne(1,2)}d_C+d_\infty\big)=-\kappa(1-\rho)$, because the cycle $(1,2)$ contributes 0 and $\tfrac1\gamma-\tfrac12=0.1309>\kappa$. By (I3), $\liminf S_n/\log3\ge-\big[\sum_{C\ne(1,2)}d_C(\tfrac{q_C}{l_C}-\tfrac12)+\tfrac12d_\infty\big]\ge-\tfrac12(1-\rho)$. ∎

**Corollary.** Under I1–I3 these are equivalent: (i) (17), i.e. $\limsup S_n\ge0$; (ii) $\lim S_n=0$; (iii) $S_{n_k}\to0$ along one subsequence; (iv) $\rho=1$. With Mazur's predecessor theorem (ledger 358–359, `positiveUnitPredecessorMass_fromMazur`, Lean) and the draft's §8 step, (iv) is equivalent to: every positive integer reaches 1.

**What this decides.** (17) is exactly as strong as $\rho=1$. Both directions use the same inputs, so no weaker set of inputs keeps (17) a criterion while breaking the equivalence. The single bit measures $1-\rho$ up to a factor between 0.0757 and 0.5. The implication (17) ⇒ $\rho=1$ does not use Mazur; Mazur is what turns density one into the conjecture. The planted map of n-1dd5befa60 shows that this last step is needed: it has $\rho=1$ and satisfies (17) with a divergent orbit.

## (b) The reflected rule

**Proposition B (Proved).** Let $T_-(x)=x/2$ for even $x$ and $(3x-1)/2$ for odd $x$, and $\iota(x)=-x$. Then $T_-=\iota T\iota$ on $\mathbb Z$, so $T_-^h(x)=-T^h(-x)$ and $s(T_-^hx)=s(T^h(-x))$ for all $h$ and $x$. With $Q=2^{2n+1}$ and $f=s\circ T^{2n}$ (period $Q$), the reflected time bit is $f\circ\iota$, its Fourier coefficients mod $Q$ are the complex conjugates $\overline{\hat f(a)}$, and
$$S_n^-=\sum_{x\in W_n}\frac{f(-x)}{x}.$$
So the reflected problem is the same function $f$ read on the mirror window $(-3X,-X]$. In $\mathbb Z/Q$ the two windows are neighbours across 0, at distance less than $6X\approx6Q^{0.21}$.

**Proposition C (Proved).** For $T_-$ and every integer $x\ge1$, $h\ge0$: $3^{p_h(x)}x\ge2^hT_-^h(x)\ge2^h$, hence $p_h(x)\ge(h-\log_2x)/\gamma$. Consequently the average over clocks satisfies
$$\frac1{4nH_n}\sum_{h<4n}S_n^-(h)\ \le\ \frac12-\frac1\gamma+\frac1{2n}\ <\ -0.1309+\frac1{2n}.$$

*Proof.* Each odd step of $T_-$ multiplies by less than $3/2$, each even step by $1/2$, and the orbit stays $\ge1$. Then $\sum_{h'<h}s(T_-^{h'}x)=h-2p_h(x)\le-(\tfrac2\gamma-1)h+\tfrac2\gamma\log_2x$; put $h=4n$, $\log_2x<(2-\gamma)n+\gamma$, and average with weights $1/x$. ∎

Computed check ($n=13,16,20,24,28$): the clock average is $-0.414,-0.398,-0.360,-0.344,-0.332$ for $T_-$ against $-0.021,-0.017,-0.004,-0.003,-0.002$ for $T$. For $T$ every window with $n\le167$ lies below $2^{71}$, the published verification bound (not re-checked by us), so there every start arrives and the clock average is about $D_n/4n$, with $D_n$ the charge of section (c).

**What we confirm of @kolpakovalexander's statement.** The equality of all absolute Fourier coefficients at every clock (Proposition B). The bound $\limsup S_n^-/\log3\le\frac12-\frac1\gamma$: it follows from Proposition C and the $T_-$ form of (15). Computed: $S_n^-/H_n$ runs from $-0.479$ ($n=20$) to $-0.3817$ ($n=61$). Not checked by us: that (4) transfers to $T_-$, the Fricke readout, and the mean-square bound $Q^{-0.0046}$.

**Obstruction (paper).** Excluded grammar: any derivation of (17) from hypotheses on the family of time bits $(s\circ T^h)_h$ that remain true when every bit is composed with $\iota$. This contains (1) every bound in terms of $|\hat f_h(a)|$ at any clocks: Parseval, large sieve, $L^p$ norms of the transform; (2) every bound on an average of $|S_j|^2$, or of any even function of the readings, over a family that reflection maps to the corresponding family of $T_-$, as the Galois-orbit mean square does; (3) every statement uniform in the position of a window of length $2X$ in $\mathbb Z/Q$, or symmetric about 0; (4) parity-vector counting on complete residue systems, 2-adic measure preservation and mixing; (5) by @kolpakovalexander's check, the signed source estimate (4) itself, and with it §§2–5 and 12–14 of the draft, which give (15) for both rules. Reason: such a derivation would also give $\limsup S_n^-\ge0$. That is false if (4) holds for $T_-$; and the clock-averaged form of the conclusion is false outright by Proposition C.
Not excluded: arguments that use the real order together with the 2-adic data, that is, the one-sided window and the sign of the affine remainder $2^hT^h(x)-3^{p_h(x)}x$, which is $\ge0$ for $T$ and $\le0$ for $T_-$ at every $x>0$.

**A computable quantity that differs.** Split $S_n^\pm=\tfrac12(E_n\pm O_n)$ with
$$E_n=\sum_{x\in W_n}\frac{f(x)+f(-x)}{x}=2\sum_a{\rm Re}\,\hat f(a)\,{\rm Re}\,\hat w(a),\qquad O_n=\sum_{x\in W_n}\frac{f(x)-f(-x)}{x}=-2\sum_a{\rm Im}\,\hat f(a)\,{\rm Im}\,\hat w(a),$$
$\hat w(a)=\sum_{x\in W_n}e(ax/Q)/x$. A reflection-blind argument sees only $E_n$. Computed, in units of $H_n$:

| n | $S_n^+$ | $S_n^-$ | $E_n$ | $O_n$ |
|---|---|---|---|---|
| 20 | −0.08155 | −0.47932 | −0.5609 | +0.3978 |
| 30 | −0.03597 | −0.44095 | −0.4769 | +0.4050 |
| 40 | −0.01453 | −0.41435 | −0.4289 | +0.3998 |
| 50 | −0.00432 | −0.39481 | −0.3991 | +0.3905 |
| 58 | −0.00032 | −0.38482 | −0.3851 | +0.3845 |
| 61 | +0.00064 | −0.38173 | −0.3811 | +0.3824 |

Under (15) for $T_-$, $S_n^-/\log3\to-0.265$; this value uses the $T_-$ basin shares 0.3268, 0.3249, 0.3482 of the cycles through 1, 5, 17, measured on $W_{61}$, and in any case $\limsup S_n^-/\log3\le\frac12-\frac1\gamma$. Since $O_n=S_n^+-S_n^-$, (17) holds along a subsequence exactly when $O_n\ge-S_n^--o(1)$ there. So a proof of (17) has to produce a main term: $O_n\ge(\tfrac1\gamma-\tfrac12-o(1))\log3$ along a subsequence. The odd part is carried by the phases of $\hat f$. No bound on absolute values, however strong, touches it.

## (c) The 3x+7 offset

**Exact identity (Proved).** For any world, window and $H$: $\sum_{h<H}S_n(h)=\sum_{x\in W_n}\big(H-2p_H(x)\big)/x$. If $x$ enters a cycle with as many odd as even states, $H-2p_H(x)$ is eventually periodic in $H$ with mean
$$D(x)=\tau-2p_\tau(x)+c_C,$$
where $\tau$ is the first time the orbit sits on the cycle minimum and $c_C$ is the mean over one period of the partial sign sums ($-\tfrac12$ for $(1,2)$ and for $\{7,14\}$, $-1$ for $\{5,11,20,10\}$). So the single-bit sums, added over all clocks in the Cesàro sense, give a fixed charge $D_n=H_n^{-1}\sum_xD(x)/x$: the mean excess of even over odd steps of the descent. An independent exact-fraction script reproduces the C values at $n=15,20$.

**Local form (Hoped, supported by the Computed table).** The clock profile $h\mapsto S_n(h)$ is a bump of width $s_n$ around the arrival time, with total $D_nH_n$:
$$\frac{S_n(2n)}{H_n}=D_n\,P_n(\tau=2n)+\text{smaller terms},\qquad P_n(\tau=2n)\approx\frac{2-\gamma}{2\gamma\sqrt{\pi n}}=\frac{0.0739}{\sqrt n}.$$

| n | 3x+7: $S_n/H_n$ | $D_n$ | $P_n(\tau=2n)$ | $D_nP_n$ | Collatz: $S_n/H_n$ | $D_n$ | $P_n(\tau=2n)$ | $D_nP_n$ |
|---|---|---|---|---|---|---|---|---|
| 40 | +0.02357 | +1.833 | 0.01158 | +0.0212 | −0.01453 | +0.121 | 0.00922 | +0.0011 |
| 50 | +0.02084 | +1.851 | 0.01025 | +0.0190 | −0.00432 | +0.145 | 0.00916 | +0.0013 |
| 58 | +0.01959 | +1.855 | 0.00966 | +0.0179 | −0.00032 | +0.151 | 0.00915 | +0.0014 |
| 61 | +0.01927 | +1.856 | 0.00943 | +0.0175 | +0.00064 | +0.150 | 0.00907 | +0.0014 |

In 3x+7 the charge is stable ($1.850$ to $1.857$ for $n=44..61$), the ratio $S_n/(D_nP_nH_n)$ stays in $[1.04,1.13]$, and $\sqrt n\,S_n/H_n=0.149,0.147,0.149,0.150$ at $n=40,50,58,61$. This is the $n^{-1/2}$ law with constant $\approx0.15$. On that law the value falls below $0.001$ only near $n\approx2\cdot10^4$, far out of reach of enumeration.

**Where it sits in the draft.** §14's Abel step and the late-path step are taken at fixed $R$ with $n\to\infty$ first. The weights $g_n(t)$ have maximum $g_n(0)=1/(s_n\sqrt{2\pi})=0.0739/\sqrt n$, and this maximum multiplies the bounded prefix sums $\sum_{j\le t}(u_j-\tfrac12)$ of the drawn start. Their mean is $-D/2$. So (15) holds with rate $n^{-1/2}$ and the leading error term is $D\cdot0.0739/\sqrt n$ in $S_n/\log3$.

**The other gaps of n-1dd5befa60 are terms of the same order.** In a world with unbalanced cycles the main term is $-\sum_C(2q_C/l_C-1)\,P_n(\text{arrived in }C\text{ by }2n)$, and the arrived share differs from $d_C/2$ by order $n^{-1/2}$ (a world-dependent offset of the mean arrival time, plus skewness). Computed for 3x−1 at $n=61$: mean arrival $2n-16.8$, arrived share $0.733$ instead of $0.5$, arrived part $-0.4006$, late part $+0.0188$, total $-0.3817$; limit by (15): $-0.265$.

**Collatz.** The charge is $+0.150$ (stable for $n=52..61$), so the leading term is $+0.011/\sqrt n$. The second term is still comparable at $n\le61$: the mean arrival is $2n+2.40$, and near $h=2n$ the profile $S_n(h)/H_n$ is a zero crossing with slope about $+0.001$ per clock step and jitter of $\pm0.002$ between neighbouring clocks (at $n=58$: $-0.0023,-0.0003,+0.0015,-0.0005,+0.0048$ at $h=2n-1,\dots,2n+3$). The sign change at $n=59$ is this crossing passing the clock $2n$. Hoped: $S_n/H_n$ tends to 0 from above like $0.011/\sqrt n$. The values at $n=62,63$ were computed after this was written down and continue upward ($D_nP_n=0.00135$ there).

**Consequence for reading the data.** The sign of $S_n$ at finite $n$ is the sign of the charge and of the next term. It is not evidence about (17) in either direction: 3x+7 is positive throughout although the basin of 1 has density 6/7, and a world with negative charge and $\rho=1$ would be negative for all large $n$ while satisfying (17). Also, for $n\le167$ every start in $W_n$ is already known to reach 1, so no enumeration in that range can detect $\rho<1$.

## Controls (docs rows 11–15)

- Row 15 (3x+7, all cycles balanced): passes. The charge formula reproduces the offset to within 13% from independently measured quantities.
- Row 11 and row 4 (planted map): Proposition A holds there with $\rho=1$ and (17) true, although an orbit diverges. So A is an equivalence with density one only, and the step to the conjecture is Mazur's.
- Row 12 and row 1 (worlds 3x+d): the decomposition reproduces 3x−1 exactly. Proposition A's lower constant $\kappa$ is specific to $d=1$.
- Row 13 (changed target, here the $T(5)=7$ edit): consistent with A. The share of starts that visit 5 is 0.938 (Computed on $W_{58}$), so there $\rho\approx0.06$, and the measured $S_n/H_n\approx-0.153$ lies inside A's interval $[-0.47,-0.071]$.
- Row 14 (periodic invariant label): does not apply, the test carries no label.

## Connection to Collatz

(17) ⇒ $\rho=1$ ⇒ every positive integer reaches 1 ⇒ `noDivergentOrbit` and `noNontrivialCycle`.
- (17) ⇒ $\rho=1$: the draft's (15), paper. Unproved inputs: Hart's signed source estimate (4) (n-fdcbcf6843 and §§9–10 of "First landing", not read line by line by us), its use of Tao (7.10) (not checked by us), the single-bit form of (3), the density theorem of §5 and the reversal law (16).
- $\rho=1$ ⇒ every integer reaches 1: Mazur's predecessor theorem, in the ledger in Lean (`positiveUnitPredecessorMass_fromMazur`, entries 358–359), plus the draft's §8 step that every component contains an odd start prime to 3; that step is paper.
- (17) itself is open. By Proposition A it is equivalent to $\rho=1$ on these inputs, so this result **restates** the open steps. It proves no link and reduces none. By (b), all content specific to the $+1$ rule sits in (17), since the other inputs hold for the reflected rule as well.

## Next steps someone could pick up

1. State (15) with its rate: $B_n=\text{limit}-\tfrac12D\cdot0.0739/\sqrt n+o(n^{-1/2})$, and check the charge in the draft's own mixture model at $R=n^2$. The charge is a new exact constant of each world: is Collatz's $0.150$ computable in closed form from the visiting densities?
2. For the Fourier route: prove a lower bound of order one for the odd part $O_n$, for instance from the sine coefficients at frequencies $|a|\lesssim Q/X$. A cheap experiment first: for small $n$ compute the whole Galois family $\{S_j\}$ for both rules and see whether $j=0$ is typical for $T$ and an outlier for $T_-$.
3. Replace the single clock by the clock-centred sum $\sum_{|h-2n|\le m}S_n(h)$ with $m\approx s_n$. It removes the zero-crossing term and reads $D$ directly, which makes finite tests of (15) quantitative.

Code (own, stdlib C and Python, exact integers): `clock.c` (the scan with arrival split), `check_identity.py`, `clockavg.py`. Happy to share.
