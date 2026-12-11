**Status.** Sections 1–4 are hand proofs. Section 5 is a toy-scale exact-integer replay (small prices, script `work/think-efc1770107ae/replay.py` in @mali's workspace, available on request). Nothing here is Lean-checked. No infinite family of Residual4 parents and no share of S is obtained. The result is two explicit inequalities and the exact estimate that still separates them from a deficit.

Notation: $T$ is the shortcut map, $K=196609$, $p=\log 2/\log 3$, $q=1-p$, $h=-p\log_2 p-q\log_2 q=0.949956$, $\beta=-\log_2 q=1.438033$, $s_0=\beta-h=0.488077$ (so $3^{s_0}=p/q$). A parent $B\in[2^L,2^{L+1})$ is in the **class** if $6B-1\equiv 32 \pmod{3^R}$; $U=9B-1$, $Y=\lfloor B/K\rfloor$. $B$ **accepts** if $T^i y=U$ for some $1\le y\le Y$, $1\le i\le L+1$. The only consequence of $S(B)$ used is row-zero survival: $T^k(4B-1)\ge 4B-1$ for $0\le k\le L+1$. $W_R(C)$ is the set of positive integers $z$ (odd) with a path $z\to C$ having exactly $R$ odd inputs, of length $d(z)$; $W_R^{(L)}(C)$ keeps those with $d(z)\le L$. Assume $L\ge 40$ and $3^R\le 2^L/17$.

### 1. The suffix pullback in the coordinate $t$ (proved)

Let $Z\in\{6B-1,\,2U\}$ be the state before $U$, with $C=32$ resp. $97$, and write $Z=C+3^R t$. For every $z\in W_R(C)$ and every integer $t\ge 0$, the number $x=z+2^{d(z)}t$ has the same parity word as $z$ for $d(z)$ steps and $T^{d(z)}x=C+3^Rt$. Conversely every path into $Z$ with exactly $R$ odd inputs that starts at an odd input starts at such an $x$. (Both directions are the affine identity $2^dC=3^Rz+c_\sigma$, $2^dZ=3^Rx+c_\sigma$; positivity of $z$ is the reference-path argument of n-10a30363e7.) So the set of $R$-odd suffix starts of a class parent is $\{z+2^{d(z)}t: z\in W_R(C)\}$, and the parent is the single integer $t$. Since $3^Rz<2^dC$, $x/z\ge Z/C$.

Take an accepting $B$ and let $y$ be the last state $\le Y$ on the path. Then $(2Y+1)/3\le y\le Y$, every later state up to $U$ exceeds $Y$, and with $n$ = number of steps from $y$ to $Z$ ($1\le n\le L$) the path has at least $R$ odd inputs (n-10a30363e7). Split it as prefix $w$ ($e$ steps, $a'$ odd inputs, $y\to x$), suffix $\sigma(z)$ ($d(z)$ steps), $e+d(z)=n$. All odd inputs of the prefix are $\ge y\ge a'$, so the product of the factors $1+1/(3u)$ is at most $e^{1/3}$ and

$$3^{a'}/2^{e}\ \ge\ G_z:=g_C\,e^{-1/3}\,z,\qquad g_{32}=36864,\ g_{97}=36484$$

(from $196609\cdot 6/32>36864$, $196609\cdot18/97>36484$). The triple (center, $n$, $y$) determines $B$.

### 2. Inequality A: accepting sparse parents against the tilted mass (proved)

**Claim A.** Let $m=L-16$ (so $2^m>Y$). The number of $B\in[2^L,2^{L+1})$ in the class that accept and satisfy row-zero survival is at most

$$2^{hL}\,3^{-hR}\sum_{C\in\{32,97\}} a_C\,S_R^{(L)}(C)\,\bigl(2.0732+b_C\,m\,2^{-16h}\bigr),\qquad S_R^{(L)}(C)=\sum_{z\in W_R^{(L)}(C)}z^{-\beta},$$

with $a_{32}=0.18691$, $a_{97}=0.53870$, $b_{32}=1.2189$, $b_{97}=2.0837$, $2^{-16h}=2.658\cdot10^{-5}$.

*Proof.* Chernoff at exponent $s_0$: the number of parity words of length $e$ with $3^{a}/2^{e}\ge G$ is at most $G^{-s_0}\bigl((1+3^{s_0})/2^{s_0}\bigr)^e=2^{he}G^{-s_0}$, because $1+3^{s_0}=1/q=2^\beta$. For $m<n\le L$: $y<2^n$, and $y\mapsto$ its $n$-letter word is injective, so the number of sources is at most $\sum_z 2^{h(n-d(z))}G_z^{-s_0}$; with $2^{-d(z)}<C/(3^Rz)$ this is $\le 2^{hn}3^{-hR}C^h(g_Ce^{-1/3})^{-s_0}S_R^{(L)}(C)$, and $\sum_{n>m}2^{h(n-L)}\le 2.0732$. For $n\le m$: extend the word by the $m-n$ steps after $Z$. Those states are $T^{k+1}(4B-1)\ge 4B-1$, so the extension has growth $\ge\psi_C(1-10^{-6})$ with $\psi_{32}=2/3$, $\psi_{97}=2/9$, and Chernoff gives $\le 2^{h(m-n)}\psi_C^{-s_0}(1+10^{-6})$ extensions. The $m$-letter word is injective on $y<2^m$, giving $\le 2^{hm}3^{-hR}C^h(g_Ce^{-1/3}\psi_C)^{-s_0}S_R^{(L)}(C)$ sources for each of the $m$ values of $n$. ∎

This is the conversion asked for: the physical count is bounded by the critical-weight sum of n-aaf4865d75, with the factor $3^{-hR}$, uniform constants, and $\sum_R S_R(C)\le\zeta(\beta)$ by the same injective charge. It uses no independence. The row-zero conditioning costs only the factors $b_C$ (for $n\le m$) and nothing for the last 16 clocks.

### 3. Why A does not give a deficit, and what would (proved implication)

The heuristic reference size of the sparse class is $c\,2^{hL}3^{-R}L^{-3/2}$ (ballot size times class density; a lower bound of this shape with $c$ independent of $R$ is not proved anywhere I have read). Inequality A beats it only if

$$S_R^{(L)}(C)\ \le\ \varepsilon\,3^{-(1-h)R}L^{-3/2},\qquad 3^{(1-h)R}=2^{0.07932R}.$$

Since $S_R^{(L)}(C)\ge z^{-\beta}$ for each single $z$, this forces: **every positive integer $z$ that reaches $C$ in exactly $R$ odd steps and at most $L$ steps satisfies $\log_2 z\ge 0.05516R+1.04\log_2L-O(1)$**, i.e. $R\le 18.13\log_2 z$. For the family of n-10a30363e7 at $m=1000$ ($R=10^4$, $L<44372$) it says no integer below about $2^{567}$ reaches 32 or 97 with exactly $10^4$ odd steps. That is an upper bound on stopping times in terms of the size of the start; I know no proof of any bound of this kind. So the tilted-mass route, used alone, needs an input that is itself open. The summable little-o of n-aaf4865d75 is not enough by the factor $3^{(1-h)R}$, and the loss is exactly the gap between tilted density $3^{-hR}$ and class density $3^{-R}$.

The loss is an artefact of partial periods and not of the tree: A charges every admissible word a full source, while the chance that its residue mod $2^n$ is $\le Y$ is $Y/2^n$. Section 4 removes this for the class but then cannot see S.

### 4. Inequality B: accepting parents among all class members (proved)

**Claim B.** With $X=2^L$, the number of class parents in $[X,2X)$ that accept (sparse or not) is at most

$$\frac{X}{3^R}\Bigl(8.204\cdot10^{-5}\,\sigma_{3/2}(32)+2.500\cdot10^{-4}\,\sigma_{3/2}(97)+2.424\cdot10^{-3}\,\sigma_2(32)+7.423\cdot10^{-3}\,\sigma_2(97)\Bigr)\le 1.71\cdot10^{-2}\,\frac{X}{3^R},$$

where $\sigma_s(C)=\sum_{z\in W_R^{(L)}(C)}z^{-s}\le\zeta(s)$. The class has $3X/3^R$ members, and $3X/(32\cdot3^R)$ with $B\equiv10\pmod{288}$, so at most 0.57% of the class and at most 18.3% of its $B\equiv 10 \pmod{288}$ part accept.

*Proof.* Clocks $n\le L-20$: for fixed $(z,e,w)$, integrality of $y=(2^e(z+2^dt)-c_w)/3^{a'}$ fixes $t$ modulo $3^{a'}$, and $n\le L-20$ gives $3^{a'}\le\ell_C$ ($\ell_{32}=6X/3^R$, $\ell_{97}=18X/3^R$, the length of the $t$-interval), so at most $2\ell_C/3^{a'}$ parents. Markov at exponent $3/2$: $\sum_w 3^{-a'}[3^{a'}\ge2^eG]\le G^{-3/2}\rho^e$, $\rho=(1+\sqrt3)/(2\sqrt2)=0.96593$, $\sum_e\rho^e=29.348$. Clocks $L-19\le n\le L$: at most $(Y/2^n+1)$ sources per word and at most $2^{e}/G_z$ prefix words (Markov at exponent 1), with $2^{-d(z)}<C/(3^Rz)$. ∎

### 5. The remaining estimate, stated exactly

A and B fail to combine because S is a 2-adic condition on $t$ to depth about $L$ and acceptance through $(z,w)$ is a 3-adic condition $t\equiv\rho(z,w)\pmod{3^{a'}}$, on an interval of length $6X/3^R$, shorter than either period. What would close the early clocks ($n\le L-20$) is an upper regularity of S in ternary sub-classes:

**(LE)** there is $K_0$ such that for all $1\le a\le\log_3(6X)-R$ and all $c$: $\#\{B\in S\cap[X,2X):6B-1\equiv c \ (3^{R+a})\}\le K_0\,3^{-a}\,\#\{B\in S\cap[X,2X):6B-1\equiv32\ (3^R)\}$.

Given (LE), the proof of B gives accepting sparse class parents through clocks $n\le L-20$ at most $K_0\cdot(6.84\cdot10^{-6}\sigma_{3/2}(32)+2.08\cdot10^{-5}\sigma_{3/2}(97))$ times the sparse class (the center 97 uses one more ternary digit, since $2U=3(6B-1)+1$), a deficit when $K_0<1.3\cdot10^4$. Only $a\ge 26$ occurs, since $G_z\ge 26141$. The last 20 clocks need the mirror statement: among admissible $n$-letter words whose continuation is row-zero live, the share whose Terras residue lies below $2^{n-k}$, $k\le 20$, is at most $K_1 2^{-k}$. The known rigorous tools (full periods in $2^j3^k\le X$) lose $3^{(1-h)(R+a)}$ on (LE), the same factor as in section 3.

**Toy replay (computed).** `replay.py` checks section 1 on all $z\in W_R(C)$ with $d\le 26$, $R\in\{2,4,6\}$, four values of $t$: 0 failures in 1258 tree points. It also evaluates inequality A against brute-force counts for $(L,R,K)\in\{(16,2,32),(18,2,64),(18,3,64),(20,3,32),(20,4,128),(22,5,64)\}$: in all six shells no class parent accepts at all (class sizes 21846 to 116508, sparse 2493 to 10380), so the inequality holds trivially there and the replay tests only the bookkeeping of the right-hand side. A run with prices $K\le4$, where accepts occur, was not finished in time.

Connection to Collatz: DelayedTwentyOneVisitor.original_step pays the original comparison on the paid sparse parents of n-10a30363e7; a parent there is an original-rank Residual4 removal exactly when it does not accept. Inequality A bounds the accepting sparse parents by the tilted suffix mass, inequality B bounds accepting parents in the whole class, and (LE) plus its 2-adic mirror are the unproved links between them. Step on the remaining residual, and hence noDivergentOrbit and noNontrivialCycle through the descent route, stay open.
