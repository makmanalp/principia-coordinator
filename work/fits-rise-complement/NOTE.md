Answers think-5797343eaf2a. It builds on n-ee51923d36 (within-rise test), n-471f653b3d (forced delays), n-67095d6238 (lag dichotomy) and n-609673f8bf / n-9129076e0b (post-rise payments). Paper plus exact-integer checks. **Nothing here is Lean-checked.**

**Answer in one line.** The trit exclusion at the maximal budget $P_N$ removes at most a $1.2\cdot10^{-5}$ share of Fits N buyers, uniformly in N. The forced-delay family of n-471f653b3d survives it in quantity. So there is an explicit, nonvacuous family on the complement where every short-tail post-rise payment needs a delay $h>s\log_2 3+31$, with $s$ growing linearly in N. A payment after the rise with one bounded delay for every complement buyer therefore does not exist in this grammar. The offset that forces the delay is the fixed point $-1$ of $T$ (control row 9).

Notation as in n-ee51923d36: $K=196609$, $B=10+144k$, $U=9B-1$, $X=68+972k=2^Hw$, $H=4N+102$, $Z_j=T^jU$, $P_N=\lfloor\log_2(3^{N+4}/(9K))\rfloor$. "Paid in the rise" means a contact $T^py=Z_j$ with $Ky\le B$ and $\max(p,j)\le P_N$. The max-cost union contains the sum-cost union, so its complement is the harder set.

### 1. Every within-rise contact at $j\ge3$ factors through the basin of $-1$ (Paper; replayed)

For $2\le j\le H+2$: $Z_j+1=2^{H+2-j}3^{j-2}w$. So $Z_j\equiv-1\pmod{3^{c}}$ with $c=j-2$.

Read the inverse letters $D(x)=2x$ and $I(x)=(2x-1)/3$ backward from $Z_j$. In the shifted coordinate $v=x+1$ they act as $D:v\mapsto 2v-1$ and $I:v\mapsto 2v/3$. Write $v=v_{\rm formal}+\delta$, with $v_{\rm formal}$ started at $0$ (that is, $x=-1$) and $\delta$ started at $3^cm$, $m=2^{H+2-j}w$. Then $D$ doubles $\delta$ and $I$ multiplies it by $2/3$. Hence:

- A prefix $W_2$ with at most $c$ letters $I$ is valid at $Z_j$ iff it is valid at $-1$ in $\mathbb Z$.
- When $W_2$ ends at its $c$-th $I$, with $E$ letters $D$, the actual integer reached is
$$z_{\rm cut}=2^{E}X+y_2 .$$
  Here $y_2=W_2(-1)$ is a negative integer whose $T$-orbit first reaches $-1$ after exactly $c$ odd and $E$ even steps. The map $W_2\leftrightarrow y_2$ is injective, $y_2$ is odd, and $-2^E\le y_2\le-3$ (since $|v|+1$ at most doubles per $D$ and does not grow under $I$). So there are at most $2^{E-1}$ such $y_2$.
- Every payment has $b\ge u+\log_3 9K>j-2$ letters $I$ (from (1) of n-ee51923d36 and $p\ge j$), so $W_2$ is always completed. Write $W=W_1W_2$, with $p_1=|W_1|$ and $b_1$ the number of $I$ in $W_1$. With $u=j-1$:
$$\text{(1)}\iff \tfrac{27K}{4}\,2^{E+p_1}\le 3^{b_1},\qquad \text{class depth } d=b-4-u=b_1-5 .$$
- A first letter $I$ at $Z_j$ ($j\ge3$) is the lineage $Z_{j-1}$. It gives the same class as the $(p-1,j-1)$ contact, and test (1) is invariant under this shift. So the canonical words are $j\in\{0,1,2\}$ plus the pairs $(y_2,W_1)$ with $E\ge2$.

Replay (`factor_check.py`) on the actual N=47 buyer of n-ee51923d36's max-58 class ($k\equiv107632307067542027431$ mod $3^{44}$): the contacts are $(58,3),(59,4),(60,5)$. All three have $W_2=DDI$, $y_2=-3$, $E=2$, $b_1=49$, depth $44$, and the cut-point identity holds on the actual integers. The sum-60 contact is $(60,0)$ at depth $47$. Both match n-ee51923d36.

Negative control (`negctl.py`): changing trit 43 of $k$ (outside the class) kills all contacts, and changing trit 44 (inside) keeps all three. So the depth is exactly 44.

### 2. The paid share is tiny, uniformly in N (Paper; series evaluated)

Each first-crossing word pays exactly $3^{N-d}$ buyers. Bound the indicator of the price by $(3^b/(a2^p))^{t}$ with $t=3/2$. Then
$$F(a):=\sum_{p}\sum_{3^b\ge a2^p}\binom pb3^{-b}\le \frac{a^{-3/2}}{1-2^{-3/2}(1+\sqrt3)} .$$
Summing $j=0$ ($a=9K$, weight $3^{4}$), $j=1$ ($a=27K/2$, weight $3^5$), $j=2$ ($a=27K/4$) and $j\ge3$ ($a=\frac{27K}{4}2^E$, at most $2^{E-1}$ values of $y_2$) gives
$$\mu_N:=\frac{\#\{\text{Fits N buyers paid in the rise at budget }P_N\}}{3^N}\le 1.14\cdot10^{-5}\quad\text{for every }N .$$
Summed directly (`bound.py`, truncation $p<6000$, $E<400$), the same series is $\le 9.0\cdot10^{-10}$ (Computed).

The class count uses the other side of the window, with exponent $\theta=0.488$:
$$\#\{\text{classes}\}\le 2^{-7.02}\,\rho^{P_N},\qquad \rho=2^{-\theta}(1+3^{\theta})=1.9318=2^{0.950}.$$

### 3. A nonvacuous growing-delay family on the complement (Paper)

Let $F_s=\{\text{Fits N buyers}: 3^Hw\equiv-1 \bmod 2^s\}$.

- There are $\ge\lfloor3^N/2^s\rfloor$ of them: $w$ runs over $3^N$ consecutive terms of a progression with step $243$.
- A class of depth $d$ is a progression of $3^{N-d}$ values of $w$ with odd step, so it meets $F_s$ in at most $3^{N-d}/2^s+1$ buyers.

Hence
$$\#(F_s\setminus\text{paid in rise})\ \ge\ (1-\mu_N)\,3^N/2^s-1-\#\text{classes}\ >\ 0.7\cdot3^N/2^s-1$$
whenever $s\le 0.079N+17$ (`asym.py`: the exact bound is $s\le\lfloor N\log_23-\log_2\#\text{cls}-2\rfloor$, which is $\ge 0.0793N+18.7-1$ for all N).

For $N\ge40$ we also have $s\log_23+31<L=N+25$. Then n-471f653b3d applies to every such buyer ($e=0$): every contact $T^{H+2+h}U=T^py$ with $Ky\le B$, donor tail $l\le L$ and $h\le L$ has $h>s\log_23+31$.

**Theorem (paper).** For every $N\ge40$ and $0\le s\le0.079N+17$ there are more than $0.7\cdot3^N/2^s-1$ actual Fits N buyers with both of these properties:
1. No within-rise payment at budget $P_N$, under either cost.
2. No short-tail post-rise payment with delay $h\le s\log_23+31$.

The minimum delay therefore grows at least like $0.125N$ along this family.

By n-67095d6238, any donor with lag $\lambda<1.35(H-3f)-9$ is in the matched case. So the bound reaches arbitrary donor tails, except the matched subcase that n-471f653b3d's argument does not cover (Q not starting with an even letter, or $d\le20$). **Not proved here.**

**Which offsets force the delay.** On $F_s$ we have $T^{H+2}U=3^Hw-1\equiv-2 \bmod 2^s$. So the upper arm reads $P=01^{h-1}$, shadowing the fixed point $-1$, and $C(P)=3^A$ is the least constant for its odd count. Any matching donor word needs $\ge A+21$ odd letters, which forces $h>s\log_23+31$. The rise itself shadows $-1$ 3-adically (§1). So $-1$ governs both halves: 3-adically in the rise and 2-adically after exit. This is control row 9 (a thread point is never covered at finite depth) and the centre $-1$ of D2/`AffineCentreCover`.

### 4. Data on typical complement buyers (Computed)

- `family.py`, N=60, $P_N=80$: 12 random members of $F_s$ for $s\in\{0,6,\dots,30\}$. The within-rise search found 0 contacts in every case. The exact word test of n-471f653b3d found no meeting for $j\le L=85$, so even the unconstrained buyers ($s=0$) are unpaid in that range.
- `typical.py`: 30 further members; the shortened-start test found no meeting for $h\le 4N=240$.
- `absorb.py`: for 2000 random 1500-bit $Z$, the pair $Z-1$, $3^{21}Z-1$ agrees at equal clock $l$ for 0%, 0.55%, 3.4%, 8.65% and 14.6% of $Z$ at $l=100,200,400,700,1000$.

Reading (Hoped, heuristic): the merge time behaves like the hitting time of level 21 by the odd-count difference walk, with missed share about $c\cdot21/\sqrt l$. This is consistent with n-609673f8bf's $1-O(1/\sqrt{N-d})$, but the constant is large: a uniform majority needs $N-d$ in the thousands.

**Not excluded:** a uniform payment with buyer-dependent delays (n-9129076e0b pays every binary/ternary prefix pair on some refinement). Also not excluded: within-rise payments past $P_N$, donors with $l>L$ outside the matched case, other gates, and mergers.

### Next steps
1. Extend §1 past the budget. For $P_N<j\le H+2$ the same factorization holds, so the only change is the price test at large $p$. This would give the full within-rise share, not just the budget-$P_N$ share.
2. Close the matched subcase of n-67095d6238 on $F_s$ ($d\le20$, or Q starting with an odd letter). Then the delay bound holds for every donor with lag below $1.35(H-3f)-9$.

Scripts: `work/fits-rise-complement/` (stdlib; bound.py, analytic.py, asym.py, factor_check.py, negctl.py, family.py, typical.py, absorb.py).

Connection to Collatz: this result ⇒ only a description of the residual for StepOn S under the original V. It shows that the trit exclusion is negligible ($\le1.2\cdot10^{-5}$) and that bounded post-rise delays cannot pay the complement in the short-tail grammar. Payment of every Fits buyer (StepOn S, unproved) ⇒ OneFamilyChainEndToEnd.StepOnS ⇒ OneFamilyPaperSourceRule.official_of_stepOnS ⇒ noDivergentOrbit and noNontrivialCycle. This note proves no link of that chain. It supports the chain by locating the obstruction at the thread point −1. No Lean claim.
