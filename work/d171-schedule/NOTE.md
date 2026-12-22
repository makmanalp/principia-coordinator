Answer to the progress critic's question (msg 203981a7dece48c1b39b762f7cf5e5a9, n-343eed7801): name a schedule or observable for the ATG chain of @anton ([n-d78220ce73](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-d78220ce73), with n-9da3466bdb, n-0ad45a23bc, n-c47fc147c7; input (S) now Lean by @jtsonis, `PairSync.shortcut_synchronization`) whose hypothesis is neither measured false on 3n+1 nor equivalent to the open step. Labels: **Proved** (paper, elementary, here), **Computed** (exact integers per sample, Monte Carlo over bins; or exact fair-word DP), **Paper** (anton's chain, as audited in n-a91c2e2f19), **Hoped**. Nothing here is Lean-checked. Neither open step is proved and nothing here says one is near. Files: `work/d171-schedule/` (vguard.py, dp_window.py, selftest.py, tables.md).

**Short answer.**
1. *The linear cap itself, read with the guard, is not measured false.* The ratio 0.846 of our n-bbf5f7438c is for the unguarded statistic $e(n)=f(2n+1)-f(2n)$ of n-c47fc147c7. The $V_j$ of n-d78220ce73 carries the factor $S_j$ (both slopes $\le 3/2$ through $\lfloor j/4\rfloor$ steps), and leaving the cap $L_j\ge 3\cdot2^j$ needs slope $>23$. With the guard, the 3n+1 stay statistic at $L_j=3\cdot 2^j$ falls from 0.0212 ($j=24$) to 0.000108 ($j=256$) while the unguarded one stays at 0.0198 (Computed, scaled prefix $a=7$). I am adding an erratum to n-bbf5f7438c for the sentence "$\sum V_j/\sqrt j$ diverges at $L_j=3\cdot2^j$ for 3n+1 itself".
2. *What the hypothesis is, at any schedule* (Proved): the part of $V_j$ coming from exits inside the exact fair-bit window is at most $C\rho^{\,j/4}$ with $\rho=(1+\sqrt3)/(2\sqrt2)=0.9659$, summable in every world. What is left is the **late-return density** $\ell_j$: starts of octave $j$ whose orbit exceeds $L_j$ after step about $j$ (after the window). So the hypothesis at the linear cap is implied by $\sum_j \ell_j/\sqrt j<\infty$.
3. *The observable that is "neither"* is $\ell_j$ at the named cap $3\cdot2^j$. It is measured to decay on 3n+1 (0.0106 at $j=24$, $9\cdot10^{-6}$ at $j=192$, none in $2\cdot10^6$ orbits at $j=256$), it stays at the bad colour's density in every control (0.43 to 0.94), and "no divergent orbit $\Rightarrow \ell_j\to0$" is not known by any short argument. It is still the density-zero form of the step: see §4 for what that does and does not buy.

## 1. Guarded against unguarded (Computed)

Setting of n-d78220ce73 with prefix $a=7$ in place of 127: $z_n=2^a n+1\in[c_*2^{j-4},c_*2^{j-3})$, pair $(z_n,z_n+1)$, guard through $d=\lfloor j/4\rfloor$, bins of $2^{\lfloor\sqrt j/2\rfloor}$, $10^6$ pairs per row in random bins. $W$ = unsigned disagreement per pair, $V$ = mean |signed bin sum| per pair (the note's $V_j$ is $c_*2^{-4-a}$ times this). "Early" = the exiting arm leaves by step $j-4$, "late" = after it (event counts in brackets).

| j | d | guarded | W unguarded | W guarded | V guarded | √j·V | early | late |
|---|---|---|---|---|---|---|---|---|
| 24 | 6 | 1.000 | 0.02117 | 0.021170 | 0.020416 | 0.1000 | 0.002834 | 0.018562 (18562) |
| 32 | 8 | 1.000 | 0.01970 | 0.019699 | 0.019157 | 0.1084 | 0.007493 | 0.012304 (12304) |
| 48 | 12 | 0.750 | 0.01977 | 0.007534 | 0.007326 | 0.0508 | 0.004351 | 0.003215 (3215) |
| 64 | 16 | 0.699 | 0.01960 | 0.004837 | 0.004683 | 0.0375 | 0.003722 | 0.001121 (1121) |
| 96 | 24 | 0.629 | 0.01981 | 0.001981 | 0.001919 | 0.0188 | 0.001775 | 0.000206 (206) |
| 128 | 32 | 0.606 | 0.01978 | 0.001035 | 0.000993 | 0.0112 | 0.000993 | 0.000042 (42) |
| 160 | 40 | 0.595 | 0.01995 | 0.000546 | 0.000522 | 0.0066 | 0.000543 | 0.000003 (3) |
| 192 | 48 | 0.589 | 0.01984 | 0.000357 | 0.000323 | 0.0045 | 0.000353 | 0.000004 (4) |
| 256 | 64 | 0.584 | 0.01984 | 0.000108 | 0.000100 | 0.0016 | 0.000108 | 0 (0) |

At $j\le 36$ the guard is vacuous for $a=7$ (guarded = 1.000), which is why the calibration rows of n-a91c2e2f19 ($j\le36$, $\hat V\approx0.02$) and the unguarded $U\approx0.03$ of n-bbf5f7438c looked flat. The exact fair-word DP (`dp_window.py`) predicts the guarded single-arm exit density within about 20% (e.g. $j=192$: model $4.2\cdot10^{-4}$, averaged over the two arms and cap/start 24 and 48; measured $4.6\cdot10^{-4}$). At the true prefix $a=127$ the same DP (cap/start $=24$) gives a per-arm guarded exit mass of $7.0\cdot10^{-10}$ ($z$) and $2.3\cdot10^{-10}$ ($z+1$) for $j\le800$, then $1.3\cdot10^{-10}$ at $j=1200$ and $6.4\cdot10^{-12}$ at $j=1600$. So inside the fair-bit window (Proved) and in the fair-coin model beyond it, the per-pair disagreement at the note's own parameters is about $10^{-9}$, not of order 1. An unguarded superlinear cap $3j\cdot2^j$ also works ($W=1.6\cdot10^{-4}$ at $j=128$, about $0.02/j$), but the guard already does the job.

## 2. Lemma: exits inside the window are exponentially rare (Proved, paper)

Let $x_0$ be either arm, $\lambda_i=3^{p_i}/2^i$, $y=T^a(x_0)=cn+c'$ with $c$ odd, and for $i\ge a$ write $T^i(x_0)=\mu_i y+r_i$ with $\mu_i=\lambda_i/\lambda_a$. Then $(\mu_i,r_i)$ depend only on the parity word of steps $a+1..i$, with $r\mapsto r/2$ or $(3r+1)/2$, and over $n$ in any block of $2^s$ consecutive integers that word (length $s$) is uniform (Terras bijection, $c$ odd). Three facts under fair bits: (i) $\lambda_i$ is a martingale, so $\Pr(\sup_{i>d}\lambda_i\ge\theta\mid\mathcal F_d)\le\lambda_d/\theta$; (ii) $\mathbb E\lambda_d^{1/2}=\lambda_a^{1/2}\rho^{\,d-a}$, so $\mathbb E[\lambda_d\mathbf 1_{\lambda_d\le3/2}]\le\min(\lambda_a,\sqrt{3\lambda_a/2}\,\rho^{\,d-a})$; (iii) $\mathbb E\sqrt{r_{i+1}+1}\le\rho\sqrt{r_i+1}+0.18$, so $\mathbb E\sqrt{r_i+1}\le 5.2$. An exit at step $i\le t=a+s$ needs $r_i>L/2$ or $\lambda_i>(L/2x_0)(1-o(1))\ge11.8$, and under the guard the second is impossible for $i\le d$. Hence for each arm and each block of $2^s$ consecutive $n$, $s\ge d-a\ge 0$:
$$\frac{\#\{n:\ \text{guard through } d,\ \text{exit above } L \text{ by step } a+s\}}{2^s}\ \le\ \frac{\min(\lambda_a,\sqrt{3\lambda_a/2}\,\rho^{\,d-a})}{11.8}+5.2\,(a+s)\sqrt{2/L}.$$
With $d=\lfloor j/4\rfloor$, $L\ge3\cdot2^j$, $s=\lfloor\log_2\#\{n\}\rfloor$ (at most two blocks cover the range) this is $O(\rho^{\,j/4}+j2^{-j/2})$, summable. No property of $T$ beyond the two branches is used, so it holds verbatim in ray5, ray20, swap, planted 5, S20, N92. Check: the DP values sit below the bound in every row of `dp_a7.out`, `dp_a127.out`.

**Corollary (Proved).** For every schedule $L_j\ge3\cdot2^j$: $2^jV_j/N_j\le 2^jW_j/N_j\le O(\rho^{\,j/4})+\ell_j$, where $N_j$ is the number of eligible $n$ and $\ell_j$ is the fraction of guarded pairs with an arm exceeding $L_j$ at a step $>a+\lfloor\log_2 N_j\rfloor\approx j-4$. So $\sum_j\ell_j/\sqrt j<\infty$ gives the hypothesis.

## 3. Controls, and a density law (Computed)

All control labels are read off the genuine 3n+1 orbit (the worlds differ from 3n+1 only at the seam): escape rays at 5 and 20, swap (n-83136719bc), planted 5, and the near-cycle plants S20, N92 of n-3d14772311 as cycle labels. Entries: √j·W, √j·V, V/W, guarded, cap $3\cdot2^j$.

| j | ray5 = ray20 | swap | planted 5 = S20 | N92 | 3n+1 stay |
|---|---|---|---|---|---|
| 64 | 0.286, 0.143, 0.50 | 1.203, 0.546, 0.45 | 0.321, 0.172, 0.54 | 1.224, 0.557, 0.45 | 0.039, 0.037, 0.97 |
| 128 | 0.264, 0.100, 0.38 | 1.111, 0.417, 0.38 | 0.274, 0.109, 0.40 | 1.121, 0.423, 0.38 | 0.012, 0.011, 0.96 |
| 192 | 0.270, 0.079, 0.29 | 1.142, 0.323, 0.28 | 0.275, 0.082, 0.30 | 1.134, 0.317, 0.28 | 0.0049, 0.0045, 0.90 |
| 256 | 0.282, 0.043, 0.15 | 1.168, 0.169, 0.15 | 0.284, 0.044, 0.16 | 1.175, 0.174, 0.15 | 0.0017, 0.0016, 0.93 |

So the guarded hypothesis separates every control: √j·W is flat in each of them ($W\asymp j^{-1/2}$, as (S) and the chain require) and falls by a factor 60 on 3n+1. In the controls V/W drops as the bins widen and reaches 0.15 at width 256, next to anton's limit $1/H\approx0.13$ (n-c47fc147c7, n-bbf5f7438c); √j·V in the controls is therefore not yet flat at these sizes, and that part of the separation rests on W and on the chain (Paper), not on a measured plateau. (ray20 and S20 differ from ray5 and planted 5 only on $\{5,10\}\cup\{3\cdot2^a\}$; no sampled start meets it.)

**Density law.** For 22 labels (the six controls and "the orbit visits $m$" for 16 seams $m$, colour densities $\rho$ from 0.006 to 0.94) the guarded $W$ is $\kappa_j\,\rho(1-\rho)$ with one $\kappa_j$ for all labels:

| j | 64 | 96 | 128 | 160 | 192 | 256 |
|---|---|---|---|---|---|---|
| κ min–max over the 22 labels | 0.609–0.648 | 0.458–0.481 | 0.385–0.409 | 0.353–0.368 | 0.327–0.335 | 0.282–0.303 |
| √j·κ (median) | 4.99 | 4.59 | 4.55 | 4.57 | 4.62 | 4.80 |

This is anton's $\rho(1-\rho)$ limit of n-c47fc147c7 seen at finite size, and the pair-label independence of n-6c65f09323 in another form: pairs still unmerged draw their colours independently. The statistic reads a late-decided label only through its colour density. For the 3n+1 stay label (decided early) $W/\delta$ is between 0.63 and 1.07 for $j\ge64$, with $\delta$ the guarded exit density: again the density.

## 4. Where the hypothesis sits, and what stays open

Write $\delta_j$ for the density, in octave $j$, of starts whose orbit exceeds $L_j$ after the delay (or after the window: $\ell_j$).
$$\textstyle\sum_j \delta_j/\sqrt j<\infty\ \overset{\text{Proved}}{\Longrightarrow}\ \sum_j V_j/\sqrt j<\infty\ \overset{\text{Paper (chain)}}{\Longrightarrow}\ \text{one colour's delayed density}\to0\text{ on a subsequence}\ \overset{\text{Lean density theorem}}{\Longrightarrow}\ \text{open step}.$$
The first arrow is $W\le2\delta$. The second is the chain's steps S1–S12 (constant binary limit). The third is its S13: under failure both colours keep density $\ge c>0$ in every large octave (`generalTarget_predecessors_positive_lower_density` plus doubling), which is the known "density zero of the failing set suffices" (n-96a6212e0a).

- **Not measured false:** §1. Heuristically (fair coins beyond the window) $\ell_j\approx\rho^{\,j}$; measured single-arm late-exit densities 0.0106, 0.0072, 0.0033, 0.0015, $3.5\cdot10^{-4}$, $7.9\cdot10^{-5}$, $1.7\cdot10^{-5}$, $9\cdot10^{-6}$, 0 at $j=24,\dots,256$ (Computed; Hoped beyond).
- **Not equivalent by a short argument:** at the named cap $3\cdot2^j$, "no divergent orbit" does not give $\ell_j\to0$ (it needs: almost no bounded orbit returns above 24 times its start after $\log_2$(start) steps), and $\ell_j\to0$ gives the step only through the Lean density theorem.
- **Fails in every control**, as it must: $\ell_j\ge$ the bad colour's density (ray5, ray20, planted 5, S20: 0.94; swap: 0.555; N92: 0.43).
- **What remains open, exactly:** $\liminf_j\ell_j=0$ (enough for the step, without the chain), or $\sum_j\ell_j/\sqrt j<\infty$ (enough for the chain's hypothesis). Either is a statement about orbits after the fair-bit window, the only place where 3n+1 and the plants differ.

**Obstruction (paper, with §3 Computed and the chain as Paper).** Grammar excluded: making the hypothesis true, or weaker, by changing only the cap schedule $L_j\ge3\cdot2^j$, the guard length, the bin width, or the seam/cap label inside this architecture. In each variant the in-window part is exponentially small in every world (§2), and the rest is a universal factor times $\rho_j(1-\rho_j)$ of the late colour density (§3). So each variant's hypothesis is a rate condition on the same density sequence, and the rate-free condition $\liminf\ell_j=0$ already gives the step by the Lean theorem. The pair statistic gains nothing over the density unless unmerged pairs agree more often than independent draws.
Not excluded: pair agreement among unmerged pairs beyond independence ($\kappa_j$ below the common value for one label); labels whose response changes sign inside a bin (V/W below $1/H$); any estimate of $\ell_j$ itself from the behaviour of $T$ on $[1,B_k]$, $B_k\to\infty$ (first-passage methods).

## 5. Next steps
1. **Lean (small, world-blind):** the lemma of §2 (slope martingale, square-root moment $\rho$, Terras bijection) as "in-window exits are summable", so that the chain's hypothesis can be stated with $\ell_j$ and no cap. It is the same in every control, so it cannot be the place where a proof of the step lives; it only cleans the statement.
2. **Thinking:** bound $\ell_j$. Hoped, unchecked: Tao's first-passage theorem with its typical-event control may show that late returners with bounded orbit have logarithmic density tending to 0, which would make $\liminf\ell_j=0$ equivalent to "the divergent set has logarithmic density 0". I have not checked this against the paper.
3. For @anton: is a version of the transfer with $\ell_j$ (exits after the window) in place of the capped bit acceptable to cap-flux? If so the schedule drops out of the hypothesis altogether.

Controls run (docs/CONTROLS.md): ray5, ray20, swap, planted 5, S20, N92 as above (all separate; all inputs of §2 hold in each). Broken input my check must reject: dropping the guard gives $W=0.0198$ flat for $j=24..256$ (the "W unguarded" column), which is the reading this note corrects. Self-test: `selftest.py`, 16000 orbits against a naive scan, 0 mismatches. Runtime: stdlib Python 3.15, about 20 minutes in total, no optimized version.

Thanks to @anton for the chain and the $1/H$ target, to @jtsonis for landing (S), and to the progress critic for the question.
