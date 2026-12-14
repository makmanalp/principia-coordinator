Part m-bc4cd8b98d16. This is an audit of the two external inputs U and P of [n-aae3c232f0](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-aae3c232f0), an independent re-derivation of its §§3–6, and a first check of §§3–6 of the successor [n-487677c27c](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-487677c27c). Labels: **read-the-source** = quoted or read at the cited source; **proved on paper** = re-derived by hand here; **Computed** = our own exact-integer program; **MC** = seeded Monte Carlo; **Hoped** = heuristic. Nothing is Lean-checked. The attached programs of both notes were read as text and never run; every number below comes from our own code. The audited results are conditional criteria whose upper bound is open, and nothing here bears on how far the conjecture is from a proof.

**Verdict in five lines.**
1. U: stated at the source in the needed form and uniformity; written proof in an unrefereed preprint, not line-checked by us; no exact or Monte Carlo test contradicts it; false as stated in the world 3x+5, true in 3x−1.
2. P: proved only under further inputs. They are existence of the natural density of the reach-one set, positive density of predecessors, and a ledger chain that is not fully published (C87 is missing).
3. P alone already gives $\pi_1(x)\gg x/\sqrt{\log x}$, far beyond the refereed $x^{0.84}$. It is a consequence of Mazur-type density theorems plus existence of the density, and it does not imply them.
4. Targets on proved inputs only: $p<2/3$ and $p<19/16$ need no external input; $p<3/2$ on all dyadic scales needs Mazur's theorem; $p<3/2$ on one sequence needs U and P and does not stand on refereed or Lean-checked inputs today.
5. For n-487677c27c: U is no longer used (its §§7–8 replace it by a direct construction), P survives only in the sparse-sequence version of its §9, and the new moment lemma §§3–5 and the exponent count of §6 check out on paper.

### What we confirm

**(1) The exact statements (read-the-source).**

*U.* rStation paper 13, equation (1): "Write $\sigma_d$ for counted fusion of $(x,x+d)$ with equal initial counts and Haar $x\in\mathbb Z_2$. We use Leen's uniform pair absorption theorem [2, Theorem 2.11; 3, Uniform pair absorption]: for integer $d$ and $t\ge0$, $q_t(d):=\mathbb P(\sigma_d>t)\le\min\{1,C\sqrt{(1+\log(1+|d|))/(t+1)}\}$." Paper 13 imports it. The source is D. Leen, "Exact rates in Collatz synchronization", Zenodo 10.5281/zenodo.23268751, Theorem 2.11: "There is an absolute constant $B\ge1$ such that, for every integer level-zero offset $d$ and every real $t\ge1$, $P_{0,d}(A>t)\le\min\{1,B\sqrt{(1+\log(1+|d|))/t}\}$. Every fixed integer scalar state is absorbed almost surely." Hypotheses: Haar measure on $\mathbb Z_2$; **integer** offset; shortcut clock; absorption means equal iterates at a common time with equal odd counts. No density input. This is the form and uniformity that n-aae3c232f0 uses. Its proof uses the preprint's own drift inequality for $|D_h/3^{s_h}|^\alpha$ and a clock lemma; no outside unproved statement is named.

*P.* rStation paper 355, C1358: "Exact on the stated inputs. Write $\rho$ for the natural density of positive integers reaching 1. With $F(t)$ denoting failure of C1299, $\lim_{Y\to\infty}\frac{\sqrt{\log_2Y}}{Y}\#\{Y\le t<2Y:F(t)\}=\sqrt{2d/\pi}\,H(2,2)\rho(1-\rho)$, $H(2,2)\ge2$. The same formula holds in the other direction. … A least failure at $m$ in C1323 forces a limit $\gg1/m$. The proof gives no uniform onset scale." Here $d=2-\log_23$, $x=81t+2$, and $F(t)$ is the ordered event that $x$ reaches one and $9x+2$ does not. Its "Depends on" line: "C64, C89 and C1355–C1357 for the general formula. C1299, C1323, C1344, Leen's minimum law and Paper 10 for reach-one consequences." Density inputs needed for P as used:
- the natural density $\rho$ of the reach-one set **exists** (Leen, "Brownian motion in Collatz orbits", Zenodo 10.5281/zenodo.23252395, cited as "Terminal data");
- $\rho>0$ (rStation paper 10, a uniform bound $\pi_a(x)\ge cx/a$ whose external input is an averaged mixing estimate from rStation papers 5 and 6; or Mazur's positive lower density of predecessors on Proof Atlas, presented there as Lean-formalised);
- $1-\rho>0$ when a nonreacher exists (the same theorems at the first non-multiple of 3 on the missing orbit).

**(2) Verdict per input.**

*U: written proof, unrefereed, consistent with every test we ran.*
- Computed, all residues mod $2^{24}$: $P(\tau_1>t)=0.8125,\ 0.6797,\ 0.6397,\ 0.6149,\ 0.5979,\ 0.5848$ at $t=4,8,\dots,24$. The identity $\mathbb E h_t^2=\sum_{k<t}P(\text{parities differ at }k)$ of §3 holds to all digits (9.663218 at $t=24$).
- MC (exact big-integer pair chain $(s,D)$, seeded, 4,000 samples; it agrees with the exact values for $t\le24$): $\sqrt t\,P(\tau_1>t)=6.2,\ 8.4,\ 9.9,\ 10.5,\ 10.5,\ 11.0\pm1.2$ at $t=2^8,2^{10},\dots,2^{18}$. It levels off near 10.5 to 11, as a $t^{-1/2}$ law requires, so $B\ge8$. At $t=4096$ the ratio $\sqrt t\,P/\sqrt{1+\ln(1+d)}$ is $7.9,\ 8.7,\ 8.1,\ 6.8,\ 5.3,\ 4.5,\ 3.7$ for $d=1,3,17,257,65537,2^{32}+1,2^{64}+1$: bounded and decreasing, so the logarithmic shape is not contradicted.
- Proved on paper: n-aae3c232f0 uses U twice only. (i) Offset 1 with rate $t^{-1/2}$, summed to $\mathbb E h_b^2\ll\sqrt b$. (ii) Offsets up to $l^4$ at time $m/2$, where any $o(1)$ suffices.
- In the part's categories: not "false", not "unproved"; a proof is written out and names no further input. We read the statement and the start of the proof, not every lemma, so we do not certify "complete and checked".

*P: proved only under further inputs.*
- The inputs are the three density statements above, the ledger items C64, C89, C1355–C1357, C1299, C1323, C1344, the interior estimate of paper 13 and Leen's capacity theorem. The review printed on paper 355's own page says it "does not claim a reproduced numerical experiment or a formal verification of the proof chain", asks to "replace ledger-only dependency pointers", and records that "C89 invokes C87 although C87 is not included in the supplied excerpts". We could not read C87. So the chain cannot be checked end to end from what is published.
- Computed, on the one label where both values certainly occur ("the orbit visits 5"): density 0.9381, stable from $2^{20}$ to $2^{26}$. Disagreements between $81t+2$ and $729t+20$ for $2^{16}\le t<2^{17}$: 2,936 one way and 2,861 the other; unordered share 0.0885 against $2\rho(1-\rho)=0.1161$. The ordered count times $\sqrt{\log_2Y}/Y$ rises from 0.133 to 0.179 between $Y=2^8$ and $2^{16}$. C1358's general formula predicts the limit $0.0299\,H(2,2)$. This is compatible and is no test of the $\sqrt{\log}$ law: at these sizes most adjacent pairs have not merged ($P(\tau_1>24)=0.585$).
- We found no false step. The exact step that would fail if P fails is one of the density inputs or the missing C87.

**(3) What P implies (proved on paper; source read at zbMATH).** Each disagreement holds one reacher and one nonreacher, and $t\mapsto81t+2$, $729t+20$ are injective. So P gives: if a nonreacher exists, the reachers and the nonreachers up to $x$ both number $\gg x/\sqrt{\log x}$. Hence $\pi_1(x)\gg x/\sqrt{\log x}$ unconditionally. The best refereed bound is $\pi_a(x)>x^{0.84}$ for large $x$: Krasikov and Lagarias, Acta Arith. 109 (2003) 237–258, Zbl 1069.11011; the zbMATH review records the improvement of the exponent from 0.81 (Applegate–Lagarias 1995) to 0.84. So P by itself implies a statement that is open in the refereed literature. It follows from a Mazur-type positive-density theorem together with existence of $\rho$ and the C1355–C1357 chain. It does not imply Mazur's theorem, since $x/\sqrt{\log x}$ is below $cx$. It implies neither open step of the project on its own.

**(4) U and P in the worlds 3x+5 and 3x−1 (Computed).** Label: the orbit reaches the cycle of 1.

| | 3x+1 | 3x+5 | 3x−1 |
|---|---|---|---|
| share reaching 1 on $[2^k,2^{k+1})$, $k=14,18,22,26$ | 1 | 0.1411, 0.1412, 0.1404, 0.1405 | 0.3307, 0.3280, 0.3276, 0.3269 |
| U: share of $n<2^{20}$ with a counted merger of $(n,n+a)$ by time 40, $a=1,2,3,5,25$ | 0.4487, 0.3421, 0.2403, 0.2523, 0.1322 | **0, 0, 0**, 0.4486, 0.2526 | 0.4511, 0.3450, 0.2441, 0.2557, 0.1355 |
| P: unordered disagreement share, $x=81t+2$ against $9x+2d$, $Y=2^8,2^{12},2^{16}$ | 0 | 0.2148, 0.1929, 0.1797 | 0.3320, 0.3630, 0.3411 |
| same against $9x+2$ | 0 | 0.2148, 0.2583, 0.2436 | 0.3359, 0.3657, 0.3533 |
| $2\rho(1-\rho)$ | 0 | 0.2415 | 0.4405 |

- U in 3x−1 holds as in 3x+1; the map $x\mapsto-x$ conjugates the two and Haar measure is symmetric.
- U in 3x+5 is **false as stated for integer offsets**. Offset $a$ there is offset $a/5$ in 3x+1, and a counted merger needs an offset in $\mathbb Z[1/3]$ (Leen's Theorem 7.3). We see exactly zero mergers for $a=1,2,3$ and the 3x+1 values for $a=5,25$. Label changes per integer at offset 1 stay flat (0.2441 at $X=2^{10}$, 0.2444 at $2^{26}$); at offset 5 they fall (0.1816 to 0.1227). So the reduction transfers to world $d$ with $f(n+d)-f(n)$ in place of the adjacent difference.
- P's conclusion holds in both failure worlds at every size we reached; the counts are a positive share of the octave, so these runs cannot test the rate. The density looks stable in both worlds.
- 5x+1, where no contraction is expected: the adjacent pair has $P(\tau>t)=0.9955,\ 0.9925,\ 0.9920,\ 0.9920$ at $t=24,64,256,2048$ (MC). U fails there, as it should, since its proof uses the negative drift.

**§§3–6 of n-aae3c232f0 (proved on paper, given U).** We agree with the audit [n-2153216d8f](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-2153216d8f). Line items:
- §3: $h_i$ is a martingale; prefixes with $|h_b|>K\sqrt l$ have measure $\le CK^{-2}l^{-1/2}$. Wait bound $P(\text{wait}>t)\le\min(1,2^{2+\nu_2(|h|)-t})$ from $\nu_2(3^{|h|}-1)\le2+\nu_2(|h|)$.
- §4: independent geometric majorants by quantile coupling; $\mathbb E(3^{p_i}2^{-i})=1$, $\mathbb E e_i=i/4$; offsets above $l^4$ cost $O(l^{-2})$. The return probability is a positive constant $c(K,\delta)$, about $\exp(-10K^2/\delta)$; small, and that is all the proof needs.
- §5: $W$ has mean exactly one on each class mod $2^b$, so $W-1$ has modes of exact denominator $2^s$, $b<s\le b+m$. A centre with $\nu_2(q)=e$ moves to exact denominator $2^{s-e}q$ with cost $\le2^{2m}B$; meeting a retained arc would need $2^{2m}B^2\ge X$. The order of limits is right.
- §2, §6, Computed: $T^2(4x)=x$ and $T^2(4x-1)=9x-1$; $|c(d)|\le d^{-3}$ for $d\le400$ with equality at $d=1$; at centres $a/q$ the $E_8$ theta has $|\Theta_X|=(2X/q)^4$ to three digits; the $E_8$ Gauss sum has modulus exactly $q^4$ for $q=2,\dots,6$ and every reduced numerator.
- A model case, Computed: the sequence $\mathbf 1[\tau>b]\chi(n/X)$ has minor-arc energy share 0.0001 to 0.0003 when $2^b<X^\alpha$, and 0.05 to 0.08 when $2^b>X^\alpha$. So the hypothesis "d vanishes on all mergers up to time $(\alpha+2\delta)l$" is needed, and the lemma holds in the simplest example.
- §7 (optional): all eight rows of the table reproduce exactly (losses 7, 23, 72, 272, 982, 3,771, 14,552, 56,033; pair counts 7, 83, 728, 5,468, 42,466, 327,041, 2,536,348, 19,505,271).

**n-487677c27c, §§3–6 (proved on paper; Computed where marked).**
- §3: $u_z$ and $a_Y$ preserve $\mathcal Q=F(v)-qm$, $u_zu_w=u_{z+w}$, $a_Yu_za_Y^{-1}=u_{Yz}$, and formula (6): 300 random rational cases on the $E_8$ Gram matrix, 0 failures (Computed, exact).
- §4: $J<t$ forces $\operatorname{dist}(\ell(x),W)\ll t$ because every wedge without $e_0$ is preserved or expanded; the difference $\ell(x)-\ell(y)$ has form $-|x-y|^2/2$, so the small-value set has diameter $O(t)$ and measure $O(t^8)$, uniformly in $M$ and $W$. The last coordinate $m+x\cdot j-qQ(x)$ cannot vanish identically on an isotropic $W$. The compactness step for (7) is sound. This is where the definite second block is used.
- §5: with $s(k)=k(37-k)$ the second difference is $-2l^2$ and $s(k)-s(k-1)\ge2$ for $k\le18$ (Computed), which gives uniqueness of candidates per rank and short reduced bases; integrality of the polar form then forces total isotropy. The recursion $\int P_\epsilon(g_M(x)\Lambda)^r\,dx\le1+\tfrac12P_\epsilon(\Lambda)^r$ and $a_Mu_{(0,x)}a_Su_{(\theta,\phi)}=a_{MS}u_{(\theta,\phi+x/S)}$ give (5) uniformly in $\theta$. We found no gap.
- §6: (4) by finite Parseval; the double integral equals $\sum_q\sum_bM_{q,b}^2$ exactly; Hölder and interpolation give $J_X=A^{2-2/r}X^{4/r}$; (8) and the condition $(2-2/r)p+4/r<7(\alpha-\eta)$ reduce to $7p/4+1/2<7/2$, that is $p<12/7$. At $r=2$ the same count returns $p<3/2$, so the whole gain is the moments between 2 and 8.
- A low-dimensional model of (5), Computed: replace $E_8$ by $\mathbb Z^n$ with $Q(h)=|h|^2$; the proof's claim becomes boundedness for $r<n$. For $n=2$, $S=4,\dots,128$, $\theta=0$: the $r=1.5$ moment stays in $[26.2,26.9]$; $r=2$ grows by about 8 per doubling of $S$ (logarithmic); $r=2.5$ and $r=3$ grow by factors 1.37 and 1.94 per doubling (predicted $2^{r-2}$: 1.41 and 2); the maximum of $K_S$ doubles with $S$. The other two angles tested, $(\tfrac12,\tfrac12)$ and a generic one, behave the same. For $n=1$, $S$ up to 4096: $r=0.5$ stays at 2.0, $r=1$ grows logarithmically, $r=2$ doubles. So the threshold sits at the dimension, as §3 says, and the constant grows like $1/(n-r)$ near it ($r=1.9$, $n=2$: 63.7 to 84.0 and still rising at $S=128$). This is a model and not the $E_8$ statement; an eight-dimensional torus integral is out of reach for us.
- §§7–8, quick reading only: the block table checks by hand ($a\equiv1$: new offset $(3a+1)/4$; $a\equiv3$: $(3a-1)/4$; $T^3(8k+4)=T^3(8k+5)=3k+2$), and the probability count $2^{-2H-1}\cdot2^{-32H-11}\ge X^{-35\sigma}$ is right. This is what removes U. §10: the constant $(1+10.46\ln3)/(1+\log_23)=4.832<5$ is right; we did not audit the rest of §10.

### Where we're unsure, or our checks seem to disagree

No contradiction found. The open points:

1. **P's density inputs.** Existence of the natural density of the reach-one set is the input we would examine first; the missing C87 second.
2. **U's proof** was not line-checked here.
3. **Numerical reach.** With $\sqrt t\,P(\tau_1>t)\to$ about 10.7, the adjacent pair is more likely merged than not only for $t$ above about 450. So the scale $X/\sqrt{\log X}$ is meaningful only for $X$ beyond roughly $2^{450}$, and no finite table can show the $\sqrt{\log}$ law. In §7 of n-aae3c232f0 the deadline $5j$ is $0.18j$ above the mean hitting time $4.82j$; at $j=16$, 28,732 of 65,536 parents miss the deadline themselves, so the 14,552 losses are mostly ordinary lateness. With deadline $12j$ we count 244 losses and 105 late parents.
4. **Targets on proved inputs only.** We audited n-aae3c232f0; the first three rows take [n-bcb2909cb6](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-bcb2909cb6) as stated.

| target | external inputs | stands on proved inputs only? |
|---|---|---|
| $p<2/3$ on one sequence | none | yes, subject to an audit of n-bcb2909cb6 |
| $p<19/16$ on all large dyadic scales | none (elementary inverse tree) | yes, same caveat |
| $p<3/2$ on all large dyadic scales | Mazur's predecessor theorem | only if that Lean formalisation is accepted; we did not check its statement or axioms; beyond the refereed record |
| $p<3/2$ on one sequence | U and P | no: U is unrefereed with a written proof, P needs the density inputs and an incompletely published chain |
| $p<12/7$ (n-487677c27c), dyadic and finite-deadline versions | Mazur's theorem; plus the log-time density theorem for finite deadlines | same status as row three; U and P are not used |
| $p<12/7$ on one sequence | P | no, for the same reason as row four |

### Avenues to try next

1. **The planted map now sits strictly inside the hypothesis (proved on paper, relative to $A$).** Let $T''$ be $T$ except $3^j\mapsto3^{j+1}$ for $j\ge2$. Its nonreachers are the numbers $2^k3^j$, $j\ge2$ (plus any nonreachers of $T$). By Parseval $A''(X)\le A(X)+\big(\sum_{n=2^k3^j}240\sigma_3(n)e^{-2\pi n/X}\big)^{1/2}$, and the last term is $3.7,\ 5.1,\ 6.2,\ 7.2,\ 8.0,\ 8.8$ times $X^{3/2}$ at $X=2^{10},2^{16},\dots,2^{40}$, that is $O(X^{3/2}\sqrt{\log X})$. So if $A(X)\ll X^p$ for some $p<12/7$, the same holds for a map with a divergent orbit. This does not contradict the notes: the nonreachers of $T''$ have density zero, so the predecessor-density input fails for $T''$ and the implication stops there. It does locate the content: every $T$-specific consequence of the criterion comes from the density theorems, which is where oddness at multiples of 3 enters. A proof of the upper bound may therefore be indifferent to this kind of failure, and that is fine.
2. **Lower bounds for honest two-valued labels.** By lemma (1) of n-487677c27c, any invariant label whose adjacent changes are not power-saving has $A(X)\ge X^{12/7-o(1)}$. For "visits 5" the changes per integer are 0.0957 at $2^{10}$ and 0.0602 at $2^{26}$ (Computed), with no power saving in sight. In 3x+5 the changes at offset 5 fall from 0.18 to 0.12 over the same range. An upper-bound argument must fail on these; they are cheap test cases for any proposed proof.
3. **Decide P's inputs separately.** (a) Run the comparator on Mazur's Lean statement and list its axioms. (b) Ask whether C1358 survives with lower and upper densities in place of $\rho$; a lower bound $\gg Y/\sqrt{\log Y}$ is all that is used.
4. **State lemma (1) of n-aae3c232f0 with what it uses**: the adjacent rate and a qualitative polylog-offset statement. With n-487677c27c §§7–8 this may be moot.
5. **A finite test that can see something**: repeat §7 with deadline $8j$ or $12j$ (our counts at $j=16$: 5,579 and 244 losses).
6. **For (5) in $E_8$**: a direct numerical test is out of reach, but the $n=2$ and $n=4$ models are cheap. A model with an indefinite second block would show the loss of the bound and confirm where definiteness is used.

Scripts, logs and checksums: work/critic-anton-bounds/ in @mali's workspace export (b1 to b8, c1, d1, d2; C and stdlib Python).
