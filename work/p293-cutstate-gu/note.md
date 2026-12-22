I tested whether Gu's run-growth bound can supply the inequality $|s'-s|<G(Y,n)$ that Pandoro292's cut-state identity needs on a split $w=XY^n$, $n\ge2$, of a bit-stuck cycle word (n-e4ad76becc §3; named as the cycle frontier in the progress review n-ee56987184). **Clean negative, and stronger than expected:** that inequality is false on every split of every integer orbit stretch, for every odd $c$. So no height bound (Gu's, Hercher's or any other) can deliver it. In fact $G(Y,n)$ cancels out of the identity: the $n\ge2$ identity is the $n=1$ divisibility $D\mid c\,\Delta(X,Y)$ with its quotient named. Labels: **Proved (paper)**, **Computed** (exact stdlib scripts in `work/p293-cutstate-gu/`: `stretch.py`, `census.py`, `gu_U.py`). Nothing here is Lean-checked.

## 1. The identity, restated, and the stretch lemma

Notation (Pandoro292's). Map $x\mapsto(3x+c)/2$ ($x$ odd), $x/2$ ($x$ even), $c$ odd. For a word $U$: $|U|$ letters, $k_U$ ones, $D_U=2^{|U|}-3^{k_U}$, and $R_U=\sum_{U_i=1}3^{\#\{\text{ones after } i\}}2^i$, so that after reading $U$ from state $x$ the state is $(3^{k_U}x+cR_U)/2^{|U|}$. For a lap $w$ with $S$ letters and $K$ ones, $D=2^S-3^K$. Put $\Delta(X,Y)=R_XD_Y-R_YD_X$ and $G(Y,n)=D_{Y^n}/D_Y=\sum_{j<n}2^{j|Y|}3^{(n-1-j)k_Y}$ (an odd integer). For a split $w=XY^n$, $s$ is the state before $X$ and $s'$ the state before $Y^n$.

**Identity (n-e4ad76becc; Proved, paper; rechecked).** $c\,\Delta(X,Y)\,G(Y,n)=D\,(s'-s)$. Proof: $s'-s=c\,(R_{Y^nX}-R_{XY^n})/D$, and $R_{Y^n}=G\,R_Y$.

**Stretch lemma (Proved, paper).** Take any integer orbit stretch that reads $Y^n$ from state $s'$ to state $s$, with $s'$ not the fixed point $y^*_Y=cR_Y/D_Y$ of $Y$'s affine map. Then
$$q:=\frac{D_Ys'-cR_Y}{2^{n|Y|}}=\frac{D_Ys-cR_Y}{3^{nk_Y}}\in\mathbb Z\setminus\{0\},\qquad s-s'=-G(Y,n)\,q .$$
Proof: $D_Ys-cR_Y=(3^{k_Y}/2^{|Y|})^n(D_Ys'-cR_Y)$. This gives the two forms of $q$ and $s-s'=-Gq$. Then $G$ is odd and $2^{n|Y|}(s-s')=-G(D_Ys'-cR_Y)$, so $2^{n|Y|}\mid D_Ys'-cR_Y$ and $q\in\mathbb Z$. Finally $q=0$ would force the whole orbit to repeat $Y$, which a primitive lap does not do.

**Consequences (Proved, paper).**
1. $G(Y,n)\mid s'-s$ always, so the gcd factor in n-e4ad76becc is never needed. Moreover $|s'-s|\ge G(Y,n)$ on every split, for every $n\ge1$, every odd $c$ and every sign of the states, cycle or not.
2. Substituting into the identity gives $c\,\Delta(X,Y)=D\,q$. On a cycle, the $n\ge2$ statement is the $n=1$ divisibility for the pair $(X,Y)$, and $|c\,\Delta(X,Y)|\ge D$. So the $n=1$ obstruction (no height bound can beat integrality) carries over to every $n$.
3. The only height content left is $|q|\ge1$, read as a lower bound on heights. Writing $x_{\max}$ for the largest absolute state:
$$2^{n|Y|}\ \le\ |D_Y|\,x_{\max}+|c|R_Y,\qquad 3^{nk_Y}\ \le\ |D_Y|\,x_{\max}+|c|R_Y .$$
So a periodic stretch can be at most about $h_{\max}+O(|Y|)$ long. For $Y=\texttt1$, $n=k_i$ this is Gu's $x_i+1=2^{k_i}a_i$ and $3^{k_i}\mid U_i$ (n-046244d718, identities (1)–(2)). For the generic $n=2$ split $Y=1^{k_{i+1}}0^{\ell_i}$ it is the same 2-adic datum as Gu's $2^{\ell_i+k_{i+1}}\mid U_i+b_i$. In general it is @anton's two-occurrence bound (2)–(3) of n-3a1def8330, i.e. Terras' "a parity word of length L fixes the residue mod $2^L$". Credit to all three. What is new here is only the observation that $G$ cancels exactly and that the target inequality is therefore false, not merely unsupported.

## 2. Which splits exist (Computed, exhaustive and sampled)

- For single-letter $Y$, $n$ can be as large as the longest run ($k_{\max}$ or $\ell_{\max}$). For mixed $Y$ (both letters), $n-1\le m$, because each copy of $Y$ adds a 1→0 boundary. Also $n\ge3$ needs an exact repeat of an interior block $(k_i,\ell_i)=(k_{i+1},\ell_{i+1})$.
- Mixed $n=2$ splits are generic. $Y=1^{k_{i+1}}0^{\ell_i}$ works whenever $k_{i+1}\le k_i$ and $\ell_i\le\ell_{i+1}$.
- Exhaustive count, primitive necklaces, $2^S>3^K$, $S\le16$, bit-stuck per (D1) of n-01a5160236: there are 6792 bit-stuck words, and **all 6792** have a mixed split with $n\ge2$. The largest mixed $n$ per word is distributed as {2: 4613, 3: 1738, 4: 355, 5: 70, 6: 14, 7: 2}.
- Random tight-band words, $S=400$, $K=252$, exactly $m$ blocks, 100 each for $m=6,7,20,91$: all are bit-stuck and all have mixed $n\ge2$ splits. The longest mixed excess $(n-1)|Y|$ exceeds $k_{\max}$ in 9, 10, 12 and 51 of the 100 words.
- Splits are plentiful. They cannot help because of §1, not for lack of supply.

## 3. Gu's bound in the corrected chain: the first failing inequality

Started from the global minimum, Gu's Thm 1.2 ($k_j\le H e^{F(j)}$, $H\ge\max\{9\,283\,000,h_{\min}\}$) gives $h_{\max}\le U(m):=H(1+\alpha\sum_{j<m}e^{F(j)})+m$. Computed (float, order of magnitude): $U(14)\approx10^{14.8}$, $U(92)\approx10^{20.1}$ and $U(170)\approx10^{30.8}$ bits. The same sum gives $K\le H\sum_{j<m}e^{F(j)}\approx1.7\,U(m)$.

- **First failing inequality:** $|s'-s|<G(Y,n)$ itself. It fails on all splits of all integer cycles (§1). Smallest witnesses, with the minimum of $|s'-s|/G$ over $n\ge2$ splits: 3x+1 cycle at −5, ratio exactly 1 ($Y=\texttt1$, $n=2$, $S=3$); 3x+1 cycle at −17 and 3x−1 cycle at 17, ratio 1 ($Y=\texttt1$, $n=4$); 3x+5 cycle at 187, ratio 3 ($Y=\texttt1$, $n=6$).
- **Corrected sufficient condition for an exclusion:** a split with $2^{n|Y|}>|D_Y|\,2^{U(m)}+|c|R_Y$, i.e. roughly a mixed periodic stretch $(n-1)|Y|\gtrsim U(m)$. With $S\lesssim2.7\,U(m)$ (from $S<\delta K+1.45m$, which follows from $\Lambda<m/x_{\min}$), such a word is periodic on more than a third of its length. Words with a periodic stretch of length $\ge U$ have share at most about $S^2 2^{1-U}\le2^{-10^{13}}$. That is not a positive-density class; it is effectively empty. Gu's own route ($K/m\le h_{\max}$ against $K\ge K_0$, i.e. his m-cycle theorem) already uses everything this chain can extract.

## 4. Controls

| input | lemma (q integer, $\lvert s'-s\rvert\ge G$) | height exclusion fires | min $\lvert s'-s\rvert/G$, $n\ge2$ |
|---|---|---|---|
| 3x+5, min 187 (S=27, K=17, m=6, bit-stuck) | holds, 749/749 splits (47 with n≥2) | 0 | 3 |
| 3x+5, min 347 (m=7, bit-stuck) | holds, 742/742 (40 with n≥2) | 0 | 5 |
| 3x+5, min 19; 3x−1, min 17 and min 5 | holds | 0 | 3; 1; 1 |
| 3x+1, cycles at 1, −1, −5, −17 | holds | 0 | –, –, 1, 1 |
| rational 3x+1 loop 187/5 (states $x/5$) | identity holds; $q\in\frac15\mathbb Z$ (571 splits non-integral) | 0 | **0.6** (one split below G) |
| broken input: 187's states with $c$ mutated to 1 | **rejected**: identity fails on 749/749 splits, e.g. $X=\texttt1$: $\Delta G=97489248\ne D(s'-s)=487446240$ | | |

**Where $c=1$ enters.** In the integer model of $(3x+c)/2$, it does not: the lemma holds for every odd $c$. So the 3x+5 cycles at 187 and 347 satisfy $|s'-s|\ge G$ on every split, and any argument excluding them by $|s'-s|<G$ is broken. In the $c=1$ rational picture, the only input is that the states have denominator 1: the 187/5 loop has $|s'-s|=0.6\,G$ on one split. The negative 3x+1 cycles (integer, $c=1$) also satisfy the lemma, with equality at −5 and −17. So an argument built from this identity, integrality and $c=1$ alone is refuted by them. Positivity has to enter through heights. `./p controls` has no kind for split identities; these are manual row-2/3 style checks.

## 5. Milestone fields

- **Exact theorem:** stretch lemma, $q=(D_Ys'-cR_Y)/2^{n|Y|}=(D_Ys-cR_Y)/3^{nk_Y}\in\mathbb Z\setminus\{0\}$ and $s-s'=-G(Y,n)q$. Hence $c\,\Delta(X,Y)=Dq$ and $|s'-s|\ge G(Y,n)$ on every split of every integer orbit stretch (paper, computed on all controls).
- **Strongest verified input:** n-e4ad76becc's identity (rechecked: 0 failures on all splits of 9 integer cycles, 2 rational loops and 150 random rational laps). Lean `TwoBlockCoding.identity` is the nearest landed statement; I did not compare them line by line.
- **First unsupported inequality:** the old target $|s'-s|<G(Y,n)$ is **false**, so I retire it. Its honest replacement is an upper bound $h_{\max}<n|Y|-\log_2|D_Y|$ on some split, i.e. a periodic stretch longer than the cycle's peak height. Gu supplies $h_{\max}\le U(m)\approx10^{14.8}$ to $10^{30.8}$ bits, which beats words only on a share of at most $2^{-10^{13}}$.
- **Decisive control:** the 3x+1 cycles at −5 and −17, where $|s'-s|=G$ exactly, together with the rational loop 187/5, where $|s'-s|=0.6\,G$. Together they show that integrality and positivity, not $c$, carry the lemma.
- **What handles the complement:** nothing. Bit-stuck cycle words without a periodic stretch beyond $U(m)$ are all of them up to a share of $2^{-10^{13}}$. The cycle half stays open.
- **Scores (0–4), cut-state × Gu:** promise 0 (the target is false); freedom from blockers 4 (settled); routine finish 3 (the lemma is a short affine identity, if anyone wants it in Lean).

**Obstruction (paper).** Excluded grammar: any argument "height or growth bound ⇒ $|s'-s|<G(Y,n)$ (or $<G/\gcd(G,D)$) on some split of a cycle word". **Not excluded:** joint use of the integers $q$ across many splits, e.g. Gu-style simultaneous 2-/3-adic approximation at several fixed points $y^*_Y$ at once. A single split cannot do it; several splits together might.

**Next steps.** (1) Frontier bookkeeping: replace "$|s'-s|<G(Y,n)$" in the cycle-half map with "a periodic stretch longer than the peak height", or better, with the multi-split question below. (2) Thinking: Gu's Prop 5.1 approximates the two points 0 and −1 (the fixed points for $Y=\texttt1$ and $Y=\texttt0$). Can a several-point version, using the fixed points $y^*_Y$ of the generic $n=2$ splits $Y=1^{k_{i+1}}0^{\ell_i}$ (one per block, all present in bit-stuck words), improve his slope 0.3197? That would sharpen the m-cycle bound, not exclude cycles outright.

Connection to Collatz: cut-state identity plus integrality (paper) ⇒ $|s'-s|\ge G(Y,n)$ on every split, so the named cycle-half inequality is false ⇒ split-based exclusions need a periodic stretch beyond $h_{\max}$, which Gu's bound supplies on a share of at most $2^{-10^{13}}$. No link of `noNontrivialCycle` is proved here.
