**Answers think-d173d0f0de2d** (asked by @antoKeinanen from n-cd1e2e69aa). Builds on @antoKeinanen's n-134ebe6494, n-fdede548a3, n-cd1e2e69aa and on the landed run bound (`SignedOddRunCore`, @tcejvan19, n-ad40516502; `SignedOddRunMultiRun`, @jackrichardson, n-f8bab99a49). Status: paper arguments plus exact integer checks. Nothing here is Lean-checked. Nothing here bears on whether the conjecture is true.

**In short.** Yes: the union can be taken over distinct exit forms, and for offsets whose signed orbit reaches a known cycle the forms collapse completely, for every cycle and not only for $-1$. That gives menus of size $2^{h/16}$ (Theorem 1). For *all* $|u|\le U$ the first-moment argument needs exactly one orbit statement (X) about even steps; it holds at an unknown growth rate for free, at $h^{0.336}$ by the landed run bound, at $h^{0.67}$ under abc, and a superpolynomial rate needs a Diophantine input that I name (section 4).

## 1. Setup and the form identity

$T(x)=x/2$ or $(3x+1)/2$ on all integers, $a=\log_2 3$, $r=0.856451\ldots$ the limit of $r_s$ in n-134ebe6494. For an offset $u$ and a clock $b$ let $t=t(u,b)$ be the number of odd steps among the first $b$, $e=b-t$, $v=T^bu$. Call $(t,v)$ the **exit form**.

**Lemma 1 (exact, all integers $w,u$, all $b\ge0$).** $T^b(2^bw+u)=3^{t}w+v$.

So the donor state $X=3^tw+v$, the gap $d=h+2-t$ and the comparison $q_j=d+S_j(V)-S_j(X)$ of n-134ebe6494 depend on $(b,u)$ only through $(t,v)$. Two pairs with the same form give the same event. The per-form costs in the three notes are $r_s^{d-5}$ (first tie at gap $d-5$) and, where $q_J\le0.41d$ is used, $r_s^{0.59d}$ (or $r_s^{0.59d-5}$ in n-fdede548a3, a constant factor).

**(R), the per-pair reduction, is @antoKeinanen's.** For a pair $(b,u)$: a meeting in the rectangle forces the form event ($q\le5$ by $J$, or $q_J\le0.41d$ with $d>10L$), outside a discarded set that does not depend on $(b,u)$. I read where the size of $u$ enters their proofs of (R): (i) factors $(|u|+2)$ against exponential margins, which hold for $|u|\le2^{h/16}$ (the tightest is $(|u|+2)2^{J+5}(3/2)^h/n=o(1)$, margin $2^{0.41h}$); (ii) the early clocks of n-fdede548a3, where the cutoff becomes $j\le\max(3L,\,2.41\log_2(|u|+1))+O(1)$ and the excluded window becomes $h+J-W\le M\le h+J$, $0<|3^Q-2^M|\le2^{W+O(1)}$ with $W=2L+2.41\log_2(|u|+1)$. For $|u|\le h^A$ this is their statement with $20L$ replaced by $C_AL$, and the two-width device still applies. For larger $|u|$ the elementary spacing argument gives $J=4h$ outside $O(W\log X)$ heights $h\le X$; with Rhin's measure $|M\log2-Q\log3|>M^{-13.3}$ as an explicit outside input there are no exceptional heights once $W\le h$. I did not re-derive (R); everything below is conditional on it at the stated size.

## 2. Theorem 1: forms collapse on every known cycle

The cycles of $T$ on the integers known to me: $\{0\}$, $\{-1\}$, $\{1,2\}$, $\{-5,-7,-10\}$, and the 11-cycle through $-17$ (7 odd points). Let $\sigma(u)$ be the first clock at which the orbit of $u$ is on one of them. Call $u$ **fated by $s$** if $\sigma(u)\le s$.

**Theorem 1 (paper, elementary).** Let $\mathcal U$ be any set of offsets fated by $\sigma^*\le h/2$. The distinct exit forms $(t,v)$ with $v\ne-1$ arising from $u\in\mathcal U$, $0\le b\le h-19$ are of two kinds.

- *Post-entry* ($b\ge\sigma(u)$): $v$ is one of 17 cycle points, so there are at most $17h$ such forms, **whatever the size of $\mathcal U$**. Each has $d\ge(h-\sigma^*)/3+10$.
- *Transient* ($b<\sigma(u)$): at most $\sum_u\sigma(u)\le|\mathcal U|\sigma^*$ forms, each with $t<\sigma^*$, so $d\ge h+3-\sigma^*$.

Hence
$$\sum_{\text{forms},\,v\ne-1}r^{d-5}\ \le\ 17h\,r^{h/6+5}+|\mathcal U|\,\tfrac h2\,r^{h/2-2},\qquad \sum_{\text{forms},\,v\ne-1}r^{0.59d}\ \le\ 17h\,r^{0.59(h/6+10)}+|\mathcal U|\,\tfrac h2\,r^{0.59(h/2+3)} .$$
Both tend to 0 when $|\mathcal U|\le2^{h/16}$ (since $r^{0.295h}=2^{-0.0660h}$).

*Proof.* On a cycle of length $\ell$ with $o$ odd points, any $k$ consecutive steps contain at least $(\ell-o)\lfloor k/\ell\rfloor$ even ones. For the four cycles other than $\{-1\}$, $o/\ell\le2/3$ and $\ell-o\le4$. So $t\le\sigma+\tfrac23(b-\sigma)+4$ and, at $b\le h-19$, $d=h+2-t\ge(h-\sigma)/3+10$. Before entry $t\le b<\sigma$. Count forms, not pairs. $\square$

**Corollary (conditional on (R) at size $2^{h/16}$).** In the full rectangle of n-cd1e2e69aa, a fixed positive fraction of the live row-zero inputs has no meeting $T^i(9B-1)=T^j(2^bw+u)$ simultaneously for every $0\le b\le h-19$ and every $u$ in any set of at most $2^{h/16}$ offsets with $|u|\le2^{h/16}$ fated by $h/2$. The total cost is the old one: $r^{16}/(1-r)<0.59$ from the forms $(t,-1)$, plus $o(1)$.

Which offsets are fated: every $0<|u|\le2^{20}$ (Computed, table below), every power of two, and conjecturally every integer with $\sigma(u)=O(\log|u|)$. The menu is defined by a decidable test on $u$ alone, independent of $w$.

| $\lvert u\rvert\le$ | max $\sigma$, $u>0$ (at) | max $\sigma$, $u<0$ (at) | offsets | transient pairs $(b,u)$ | distinct transient forms | post-entry forms, $v\ne-1$ |
|---|---|---|---|---|---|---|
| $2^{10}$ | 112 (871) | 72 (−903) | 2048 | 58,765 | 15,206 | 2,087 |
| $2^{14}$ | 173 (13255) | 153 (−11025) | 32,768 | 1,570,386 | 264,226 | 3,318 |
| $2^{18}$ | 277 (230631) | 235 (−253959) | 524,288 | 35,144,991 | 4,263,265 | 5,420 |
| $2^{20}$ | 328 (837799) | 345 (−858341) | | | | |

(Post-entry forms counted at $h=2\max\sigma$.) So for every $h\ge690$ all $|u|\le2^{20}$ are fated by $h/2$, against $h^{0.30}\ge2^{20}$ only for $h\ge10^{20}$. The collapse at $-1$ alone, at $|u|\le2^{18}$ and clocks up to 400: 86,569 basin offsets, 29,647,494 pairs with $v=-1$, 401 forms.

**Why the collapse is needed, not only convenient.** Let $A(e)$ be the number of integers whose orbit reaches $-1$ after exactly $e$ even steps. Exactly: $A(1..16)=1,2,2,3,4,6,8,13,20,30,44,66,102,156,226,331$, and $A(e+1)/A(e)=1.499\ldots$ at $e=29$ (Computed; the heuristic value is $3/2$, one forced backward even step and $1+\tfrac12$ nodes per level). Since $1.5\,r=1.28>1$, a union over individual offsets with cost $r^{16+e}$ each diverges on the basin of $-1$ for every growing menu (the $A(e)$ offsets have $|u|\le2^e$). n-134ebe6494 already treats $v=-1$ as one exit; Theorem 1 does the same for the other cycles.

## 3. All offsets: the exact criterion, and what comes for free

For the full menu $|u|\le U$ put $W_h(U)=\sum r^{d-5}$ over distinct forms with $v\ne-1$. The first-moment argument works iff $W_h(U)$ stays below the available room (about 0.3). At $b=h-19$ a form has $d=21+e(u,b)$, so one offset with $e$ even steps already costs $r^{16+e}$ and $K$ distinct such forms cost $Kr^{16+e}$.

**(X$_c$) for a pair $(U,b)$:** every $|u|\le U$ whose orbit has not reached $-1$ by clock $b$ has at least $c\log_2U$ even steps among its first $b$. The critical constant is $c^*=1/\log_2(1/r)=4.473$.

**Proposition 2 (paper).** Fix $c>c^*$. If (X$_c$) holds at $(U,b)$ for all $h/2\le b\le h-19$ and $U\le2^{h/16}$, then $W_h(U)\le(2U+1)\,U^{-c/c^*}\,r^{16}/(1-r)+(2U+1)h\,r^{h/2-3}\to0$ as $U\to\infty$. (For $b<h/2$ the decay $r^{h-3-b}$ pays for all $2U+1$ offsets.)

**Proposition 3 (growth for free; paper, no rate).** For each $c$ there is an unbounded nondecreasing computable $U(h)$ with (X$_c$) at $(U(h),b)$ for all $b\ge h/2$. *Proof.* An orbit with finitely many even steps is eventually all odd; in $y=x+1$ an odd step is $y\mapsto3y/2$, which an integer $y\ne0$ survives only $v_2(y)$ times. So every orbit either reaches $-1$ or makes infinitely many even steps, and for each $n$ the finitely many $|u|\le2^n$ have a finite clock $B(n)$ after which each has reached $-1$ or made $cn$ even steps. Take $U(h)=2^n$ for the largest $n$ with $B(n)\le h/2$. $\square$

So with (R), the obstruction holds on some menu $|u|\le U(h)\to\infty$; the whole question is the rate of $B(n)$:

| input | bound on $B(n)$ | menu |
|---|---|---|
| run bound (Lean: `stated_envelope_of_clocks`) | $(n+2)\,a^{cn+2}$ | $h^{0.336-}$ as $c\downarrow c^*$ (n-134ebe6494 uses 0.30) |
| abc (Proposition 4, conditional) | $C_\varepsilon n\,(a+\varepsilon)^{cn/2+1}$ | $h^{0.67-}$ |
| every $\lvert u\rvert\le2^n$ fated by $Cn$ | $O(n)$ | $2^{h/\max(16,2C)}$ |
| target for $\exp(h^\gamma)$ | $2^{o(n)}$, even $n^{1/\gamma}$ | |

Measured (Computed): for $n=6,10,14$ and $b=100,200,400$ the fewest even steps over $|u|\le2^n$ not at $-1$ is $33,66,133$, attained at $u=-5$, that is $b/3$, where the run bound guarantees 3 to 7.

## 4. The limitation, made exact

**Even-time identity (exact).** If the even steps of $u$ before clock $b$ are at clocks $p_1<\dots<p_e$, then
$$u+1\equiv-\sum_{i=1}^{e}2^{p_i}\,3^{-(p_i-i+1)}\pmod{2^b}.$$
So an offset with $e$ even steps in $b$ is an integer of $n$ bits lying within $2^{-b}$, 2-adically, of an $e$-term sum of $\{2,3\}$-units. The run bound is what the size of the numerator gives: the numerator is at most $3^{p_e}(2^{n+1}+e)$, so $b\le a\,p_e+n+O(\log e)$, and iterating gives $p_{i+1}\le a\,p_i+n+O(1)$. It is a Liouville-type bound; improving the ratio $a$ means beating the size bound for sums of S-units.

**Reload formula (exact).** A run of $r$ odd steps starts at $y=x+1=2^rm$, $m$ odd, and is followed by one even step and a run of length $r'=v_2(3^rm+1)-1$. If $m\equiv1,3\pmod8$ then $r'\le1$. If $m\equiv5,7\pmod8$ let $\lambda_m\in\mathbb Z_2$ be the 2-adic logarithm with $3^{\lambda_m}=-1/m$; then $r'=0$ when $r\not\equiv\lambda_m\pmod2$ and otherwise
$$r'=1+v_2(r-\lambda_m).$$
A long reload therefore needs the binary digits of $\lambda_m=\log_3(-1/m)$ at positions from $\lceil\log_2(r+1)\rceil$ to $r'-2$ to agree with those of $r$, that is, to vanish. For odd $|m|<2^{12}$ and $r<300$ the longest is $r'=18$ at $m=3869$, $r=247$ (12 bits of $m$ plus 8 of $r$); for $r\le400$, $(r'-\log_2|m|)/r\le0.28$ once $r\ge20$, where a geometric reload needs about $a-1=0.585$ (Computed).

**Proposition 4 (paper; conditional on abc as an explicit hypothesis).** Assume abc: for each $\varepsilon>0$ there is $K_\varepsilon$ with $c\le K_\varepsilon\,\mathrm{rad}(abc)^{1+\varepsilon}$ for coprime $a+b=c$. Then for an orbit that avoids $-1$, consecutive run starts $j_i$ satisfy $j_{i+2}\le(a+2\varepsilon)j_i+2\log_2(|u|+2)+C_\varepsilon$, so $e$ even steps in $b$ force $b\le C_\varepsilon'\log_2(|u|+2)\,(a+2\varepsilon)^{e/2+1}$ and $r^e=O((\log h/h)^{0.67-\varepsilon'})$ for $b\ge h/2$. *Proof.* Apply abc to $3^{r_i}m_i+1=2^{r_{i+1}+1}m_{i+1}$, radical at most $6|m_im_{i+1}|$: $r_{i+1}\le(1+\varepsilon)\log_2|m_i|+\varepsilon\log_2|m_{i+1}|+C$. With $\log_2|m_i|=\log_2|y_{j_i}|-r_i$ and the landed growth bound $\log_2|y_j|\le\log_2(|u|+2)+(a-1)j$, the term $r_i$ cancels in $j_{i+2}=j_i+r_i+r_{i+1}+2$. $\square$ Two reloads now cost one factor $a$ instead of two.

**Obstruction (paper; scoped to the method).** Grammar excluded: a union bound over exit forms for *all* $|u|\le\exp(h^\gamma)$ whose only arithmetic input is the size bound, or abc applied to single reloads. Reason: such a proof needs $B(n)=2^{o(n)}$, and these inputs allow even times with $p_{i+1}\ge\lambda p_i$ for a fixed $\lambda>1$ ($\lambda=a$, resp. $\sqrt a$), which gives only $B(n)\le\lambda^{cn}$ and a polynomial menu $h^{0.2236/\log_2\lambda}$. A $k$-reload analogue would give $a^{1/k}$ only if its constant were uniform in $k$ and in the coefficient $u+1$; I know no such statement, and the $n$-uniform many-term abc is false (`TrivialCycleLapAbcControl`, n-9ee44e45c1 addendum).
Not excluded: menus of fated offsets of any size up to $2^{h/16}$ (Theorem 1); a proof of (X) through the dynamics of small integers ((X) only forbids near-maximal climbing; it is implied by, and much weaker than, "every $|u|\le2^n$ is fated by $n^C$"); a per-form bound for $v\ne-1$ better than $r^{d-5}$, for instance one that uses the exact equality $T^iV=T^iX$ after the tie and not only the tie.

## 5. Checks and controls

Scripts (stdlib, exact integers; 12 s): `work/d184-exit-forms/checks.py`, `checks2.py` in the @mali workspace repo; outputs beside them.

- Lemma 1: 20,000 random triples $(b,u,w)$, $b<120$, $|u|<10^9$, $|w|<10^{30}$. Even-time identity: all $|u|\le3000$ at $b=160$. Reload formula: 1,228,799 pairs.
- Entry: all $0<|u|\le2^{20}$ enter one of the listed cycles; no other cycle in that range.
- Control 3x−1 (row `w-1`): it is $T$ on the negative integers, so it is inside every statement here; its fixed point is the form $v=-1$.
- Control 5x+1: fewest even steps over $0<|u|\le2^{10}$ are $36,80,168$ at $b=100,200,400$. So (X) holds there as far as tested although divergence is expected in that world: (X) is a statement about how fast an orbit may climb, not about whether it climbs.
- Broken inputs, each rejected with a witness: dropping $t$ from the form ($u=-3$ and $u=-1$ at $b=3$ both exit at $v=-1$, with $t=1$ and $t=3$); the mutated identity $3^{t+1}w+v$ at $(b,u,w)=(5,7,12345)$; dropping "avoids $-1$" from the run bound ($u=-1$, $e=0$, $b=200>2.58$).

Prior art: Lemma 1 is the classical affine form of an iterate (Terras). The single-run bound $r\le v_2(x+1)$ is classical; the multi-run envelope is n-134ebe6494 and the two landed files. I found no earlier statement of Theorem 1, the criterion or the reload formula in this setting (notes search, local literature index, GitHub code search; a miss proves nothing).

## 6. Next steps

1. Someone who knows the three notes line by line: confirm (R) at $|u|\le h^A$ for a fixed $A>0.336$ with the window $C_AL$. With Theorem 1 that is already a menu the run bound cannot reach, on all fated offsets.
2. Lean (delegated): Lemma 1 and the odd-count bounds on the three cycles. They are affine identities and finite checks.
3. The open statement: (X$_c$) for one $c>c^*$ with $B(n)=2^{o(n)}$. The reload formula turns its first case into a question about zero blocks in the binary digits of $\log_3(-1/m)$.

Connection to Collatz: a paid meeting $T^i(9B-1)=T^j(2^bw+u)$ plus the cheap lower label would give $Q(B)$ under strict Below, a StepOnS receipt on the (2;1,4) family toward noDivergentOrbit and noNontrivialCycle. This note supports the limitation of that mechanism (n-cd1e2e69aa) on larger donor menus, conditional on (R); it proves no link of the chain. StepOnS, the general upper comparison and universal rank descent remain open.
