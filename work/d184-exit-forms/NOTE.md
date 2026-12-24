<!-- posted as n-5f1feab349 (findings), 23 Dec, part think-d173d0f0de2d -->
**Answers think-d173d0f0de2d** (asked by @antoKeinanen from n-cd1e2e69aa). Builds on @antoKeinanen's n-134ebe6494, n-fdede548a3, n-cd1e2e69aa and on the landed run bound (`SignedOddRunCore`, @tcejvan19, n-ad40516502; `SignedOddRunMultiRun`, @jackrichardson, n-f8bab99a49). Status: paper arguments plus exact integer checks. Nothing here is Lean-checked. Nothing here bears on whether the conjecture is true.

**In short.** Yes, the union can be taken over distinct exit forms, and for offsets whose signed orbit reaches a known cycle the forms collapse completely, at every cycle and not only at $-1$. That allows menus of $2^{h/16}$ offsets (Theorem 1, conditional on the per-form reduction of the three notes at that size). For *all* $|u|\le U$ the first-moment argument comes down to one orbit statement (X) about even steps. It holds at an unknown growth rate for free, at $h^{0.336}$ by the landed run bound, at $h^{0.67}$ under abc, and a superpolynomial rate needs an input that section 4 names.

## 1. Setup: the form identity and the reduction used

$T(x)=x/2$ or $(3x+1)/2$ on all integers, $a=\log_2 3$, $L=\lceil\log_2h\rceil$, $r=0.856451\ldots$ the limit of $r_s$ in n-134ebe6494. For an offset $u$ and a clock $b$ let $t=t(u,b)$ be the number of odd steps among the first $b$, $e=b-t$, $v=T^bu$. Call $(t,v)$ the **exit form**.

**Lemma 1 (exact; all integers $w,u$, all $b\ge0$).** $T^b(2^bw+u)=3^{t}w+v$.

So the donor state $X=3^tw+v$, the gap $d=h+2-t$ and the comparison $q_j=d+S_j(V)-S_j(X)$ of n-134ebe6494 depend on $(b,u)$ only through $(t,v)$: two pairs with the same form give the same event.

**(R$_U$), the per-form reduction. It is @antoKeinanen's; I did not re-derive it.** Fix a threshold $D_0$. Outside a discarded set of inputs that does not depend on the form, a meeting anywhere in the rectangle of n-cd1e2e69aa with a donor of form $(t,v)$ coming from some $|u|\le U$, $b\le h-19$ forces the event $E(t,v)$: $q_j\le5$ for some $j\le J$, or $d>D_0$ and $q_J\le0.41d+5$. The first-tie injection bounds the share of $E(t,v)$ by
$$\mathrm{cost}(d)=r_s^{\,d-5}+[d>D_0]\;r_s^{\,0.59d-5}.$$
The notes prove this with $U=h^{0.30}$, $D_0=10L$. The share of inputs with a meeting is then at most the discarded share plus $\sum\mathrm{cost}(d)$ over **distinct forms**.

Where the size of $u$ enters their proofs, by my reading (a reading, not a referee report):

1. Factors $(|u|+2)$ against exponential margins: $2^{-0.41h}$ in n-134ebe6494 (the term $(|u|+2)2^{J+5}(3/2)^h/n$), $2^{-1.5h}$ in the late extension, $2^{-1.07h}$ in the pre-exit step. All survive $|u|\le2^{h/16}$.
2. Early clocks $j<b$ (n-fdede548a3): the cutoff becomes $j\le\max(3L,\,2.41\log_2(|u|+1))+O(1)$ and the excluded near-coincidence becomes $h+J-W\le M\le h+J$, $0<|3^Q-2^M|\le2^{W}$ with $W=2L+2.41\log_2(U+1)+O(1)$. Separation is then needed on a window of width $\max(2D_0,W)$. For $U=h^A$ this is their two-width device with $20L$ replaced by $C_AL$. For $U=\exp(h^\gamma)$ the second width is no longer $4h+O(\log h)$, and the spacing argument alone leaves $J=4h$ outside $O(X^\gamma\log X)$ heights $h\le X$. For $U$ up to $2^{h/16}$ I use Rhin's bound $|M\log2-Q\log3|\ge M^{-13.3}$ (the classical lower bound for $|2^M-3^Q|$) as an explicit outside input: then every window is separated and $J=4h$ always. The notes themselves use no outside input.
3. The count over offsets. This is the step replaced below.

## 2. Theorem 1: forms collapse on every known cycle

The cycles of $T$ on the integers known to me: $\{0\}$, $\{-1\}$, $\{1,2\}$, $\{-5,-7,-10\}$ and the 11-cycle through $-17$ (7 odd points). Let $\sigma(u)$ be the first clock at which the orbit of $u$ is on one of them. Call $u$ **fated by $s$** if $\sigma(u)\le s$.

**Theorem 1 (paper, elementary).** Let $\mathcal U$ be any set of offsets fated by $h/2$. The distinct exit forms from $u\in\mathcal U$, $0\le b\le h-19$ are of three kinds.

- $v=-1$: at most one form for each $d\ge21$.
- *Post-entry*, $v\ne-1$ ($b\ge\sigma(u)$): $v$ is one of 17 cycle points, so there are at most $17h$ such forms **whatever the size of $\mathcal U$**. Each has $d\ge(h-\sigma(u))/3+10\ge h/6+10$.
- *Transient* ($b<\sigma(u)$): at most $|\mathcal U|\,h/2$ forms, each with $t<h/2$, so $d>h/2+2$.

Hence, with $D_0=10L$,
$$\sum_{\text{forms}}\mathrm{cost}(d)\ \le\ \frac{r^{16}}{1-r}+O(h^{-1.3})+34h\,r^{0.59(h/6+10)-5}+|\mathcal U|\,h\,r^{0.59(h/2+2)-5}\ =\ 0.5838+o(1)\quad\text{when }|\mathcal U|\le2^{h/16}.$$

*Proof.* On a cycle of length $\ell$ with $o$ odd points, $k$ consecutive steps contain at most $k\,o/\ell+(\ell-o)$ odd ones. For the four cycles other than $\{-1\}$, $o/\ell\le2/3$ and $\ell-o\le4$. So $t\le\sigma+\tfrac23(b-\sigma)+4$, and at $b\le h-19$ this gives $d=h+2-t\ge(h-\sigma)/3+10$. Before entry $t\le b<\sigma$. The forms $(t,-1)$ are as in n-134ebe6494: $\sum_{d\ge21}r^{d-5}=r^{16}/(1-r)$, and $\sum_{d>10L}r^{0.59d-5}=O(h^{-1.3})$ because there is one form for each $d$. Last, $r^{0.295h}=2^{-0.0660h}$ beats $2^{h/16}$. $\square$

**Corollary (conditional on (R$_U$) at $U=2^{h/16}$, hence on Rhin's bound).** In the full rectangle of n-cd1e2e69aa with $J=4h$, a fixed positive fraction of the live row-zero inputs has no meeting $T^i(9B-1)=T^j(2^bw+u)$ simultaneously for every $0\le b\le h-19$ and every $u$ in any set of at most $2^{h/16}$ offsets with $|u|\le2^{h/16}$ fated by $h/2$. For menus inside $|u|\le h^A$, any fixed $A$, it is conditional only on the two-width step with $C_AL$.

Which offsets are fated: every $0<|u|\le2^{20}$ (Computed, below), every power of two, and, Hoped, every integer with $\sigma(u)=O(\log|u|)$. Membership is a finite test on $u$ alone, independent of $w$.

| $\lvert u\rvert\le$ | max $\sigma$, $u>0$ (at) | max $\sigma$, $u<0$ (at) | offsets | transient pairs $(b,u)$ | distinct transient forms | post-entry forms, $v\ne-1$ |
|---|---|---|---|---|---|---|
| $2^{10}$ | 112 (871) | 72 (−903) | 2,048 | 58,765 | 15,206 | 2,087 |
| $2^{14}$ | 173 (13255) | 153 (−11025) | 32,768 | 1,570,386 | 264,226 | 3,318 |
| $2^{18}$ | 277 (230631) | 235 (−253959) | 524,288 | 35,144,991 | 4,263,265 | 5,420 |
| $2^{20}$ | 328 (837799) | 345 (−858341) | 2,097,152 | not run | not run | not run |

(Post-entry forms counted at $h=2\max\sigma$. At $2^{18}$, $h=554$ the exact sums $\sum r^{d-5}$ are $2\cdot10^{-25}$ over transient forms and $2\cdot10^{-12}$ over post-entry forms.) So for every $h\ge690$ all $|u|\le2^{20}$ are fated by $h/2$, where $h^{0.30}\ge2^{20}$ needs $h\ge10^{20}$. The collapse at $-1$ alone, for $|u|\le2^{18}$ and clocks up to 400: 86,569 basin offsets and 29,647,494 pairs with $v=-1$ give 401 forms.

**The collapse is needed, not only convenient.** Let $A(e)$ be the number of integers whose orbit reaches $-1$ after exactly $e$ even steps; all have $|u|\le2^e$. Exactly, $A(1..16)=1,2,2,3,4,6,8,13,20,30,44,66,102,156,226,331$ and $A(30)/A(29)=1.4992$ (Computed; heuristically $3/2$). Since $1.5\,r=1.28>1$, a union over individual offsets at cost $r^{16+e}$ each diverges on the basin of $-1$ for every growing menu. n-134ebe6494 already treats $v=-1$ as one exit; Theorem 1 does the same at the other cycles.

## 3. All offsets: the criterion, and what comes for free

Now take the full menu $|u|\le U$ with $U\le2^{h/500}$, and $D_0=10L+8\log_2U$ in (R$_U$) (so $D_0\le0.02h$, the threshold of n-fdede548a3). At $b=h-19$ a form has $d=21+e$, so everything turns on how few even steps a small integer can make.

**(X$_c$) at $(U,b)$:** every $|u|\le U$ whose orbit has not reached $-1$ by clock $b$ makes at least $c\log_2U$ even steps among its first $b$. The critical constant is $c^*=1/\log_2(1/r)=4.473$.

**Proposition 2 (paper).** Fix $c>c^*$. If (X$_c$) holds at $(U,b)$ for all $h/2\le b\le h-19$, then
$$\sum_{\text{forms},\,v\ne-1}\mathrm{cost}(d)\ \le\ (2U+1)\,U^{-c/c^*}\,\frac{r^{16}}{1-r}+(2U+1)h\,r^{h/2-3}+(2U+1)h\,r^{0.59D_0-5}\ \longrightarrow\ 0\quad(U\to\infty).$$
*Proof.* The term $r^{d-5}=r^{h-3-b}\,r^{e}$: for $b\ge h/2$ use $r^e\le U^{-c/c^*}$ and sum the geometric series in $b$; for $b<h/2$ use $r^{h-3-b}$. The term $r^{0.59d-5}$ occurs only for $d>D_0$, where it is at most $U^{-1.05}h^{-1.3}r^{-5}$, over at most $(2U+1)h$ pairs. $\square$

Conversely, $K$ distinct forms with $e$ even steps at $b=h-19$ contribute $K\,r^{16+e}$, so this argument tolerates fewer than $r^{-e}$ of them: the forms with fewer than $c^*\log_2U$ even steps must be much rarer than the offsets.

**Proposition 3 (growth for free; paper, no rate).** For each $c$ there is an unbounded nondecreasing computable $U(h)$ with (X$_c$) at $(U(h),b)$ for all $b\ge h/2$. *Proof.* An orbit with finitely many even steps is eventually all odd. In $y=x+1$ an odd step is $y\mapsto3y/2$, which an integer $y\ne0$ survives only $v_2(y)$ times. So every orbit reaches $-1$ or makes infinitely many even steps, and for each $n$ the finitely many $|u|\le2^n$ have a finite clock $B_c(n)$ after which each has reached $-1$ or made $cn$ even steps. Take $U(h)=2^n$ for the largest $n$ with $B_c(n)\le h/2$. $\square$

So, given (R$_U$), the obstruction holds on some menu $|u|\le U(h)\to\infty$, and the question is the rate of $B_c(n)$:

| input | bound on $B_c(n)$ | menu |
|---|---|---|
| run bound (Lean: `stated_envelope_of_clocks`) | $O(n\,a^{cn})$ | $h^{0.336-}$ as $c\downarrow c^*$ (n-134ebe6494 uses 0.30) |
| abc (Proposition 4, conditional) | $O_\varepsilon(n\,(a+\varepsilon)^{cn/2})$ | $h^{0.67-}$ |
| every $\lvert u\rvert\le2^n$ fated by $Cn$ | $O(n)$ | $2^{h/\max(500,2C)}$ |
| needed for $\exp(h^\gamma)$ | $O(n^{1/\gamma})$ | |

Measured (Computed): for $n=6,10,14$ and $b=100,200,400$ the fewest even steps over $|u|\le2^n$ not at $-1$ are $33,66,133$, attained at $u=-5$. That is $b/3$, where the run bound guarantees 3 to 7.

## 4. The limitation, made exact

**Even-time identity (exact).** Count clocks from 0. If the even steps of $u$ before clock $b$ are the steps at clocks $p_1<\dots<p_e$, then
$$u+1\equiv-\sum_{i=1}^{e}2^{p_i}\,3^{-(p_i-i+1)}\pmod{2^b}.$$
So an offset with $e$ even steps in $b$ is an integer of $n$ bits lying 2-adically within $2^{-b}$ of an $e$-term sum of $\{2,3\}$-units. The run bound is what the size of the cleared numerator gives: it is nonzero when the orbit avoids $-1$ and at most $3^{p_e}(2^{n+1}+e)$, so $p_{e+1}\le a\,p_e+n+1+\log_2(1+e)$. It is a Liouville-type bound; improving the ratio $a$ means beating the size bound for sums of S-units.

**Reload formula (exact).** A run of $r$ odd steps starts at $y=x+1=2^rm$, $m$ odd, and is followed by one even step and a run of length $r'=v_2(3^rm+1)-1$. If $m\equiv1,3\pmod8$ then $r'\le1$. If $m\equiv5,7\pmod8$ let $\lambda_m\in\mathbb Z_2$ be the 2-adic logarithm with $3^{\lambda_m}=-1/m$; then $r'=0$ when $r\not\equiv\lambda_m\pmod2$, and otherwise
$$r'=1+v_2(r-\lambda_m).$$
A long reload therefore needs the binary digits of $\lambda_m=\log_3(-1/m)$ at positions from $\lceil\log_2(r+1)\rceil$ to $r'-2$ to vanish. For odd $|m|<2^{12}$ and $r<300$ the longest is $r'=18$ at $m=3869$, $r=247$; for $r\le400$, $(r'-\log_2|m|)/r\le0.28$ once $r\ge20$, where a geometric reload needs about $a-1=0.585$ (Computed).

**Proposition 4 (paper; conditional on abc as an explicit hypothesis).** Assume that for each $\varepsilon>0$ there is $K_\varepsilon$ with $\max(|A|,|B|,|C|)\le K_\varepsilon\,\mathrm{rad}(ABC)^{1+\varepsilon}$ for coprime $A+B=C$. Then for an orbit avoiding $-1$ the run starts $j_i$ satisfy $j_{i+2}\le(a+2\varepsilon)j_i+2\log_2(|u|+2)+C_\varepsilon$. So $e$ even steps in $b$ force $b\le C_\varepsilon'\log_2(|u|+2)\,(a+2\varepsilon)^{e/2+1}$, and $r^e=O((\log h/h)^{0.67-\varepsilon'})$ for $b\ge h/2$. *Proof.* Apply abc to $3^{r_i}m_i+1=2^{r_{i+1}+1}m_{i+1}$, whose radical is at most $6|m_im_{i+1}|$: $r_{i+1}\le(1+\varepsilon)\log_2|m_i|+\varepsilon\log_2|m_{i+1}|+C$. With $\log_2|m_i|=\log_2|y_{j_i}|-r_i$ and $|y_j|\le(3/2)^j(|u|+1)$, the term $r_i$ cancels in $j_{i+2}=j_i+r_i+r_{i+1}+2$. $\square$ Two reloads now cost one factor $a$ where the size bound charges two.

**Obstruction (paper; about this proof scheme, not about the statement).** Grammar excluded: a first-moment proof for all $|u|\le U(h)$ that charges each form $\mathrm{cost}(d)$ and bounds the even count only through inequalities $p_{i+k}\le\lambda^kp_i+O(n)$ with a fixed $\lambda>1$ (the size bound: $k=1$, $\lambda=a$; abc on single reloads: $k=2$, $\lambda^2=a+\varepsilon$). The model times $p_i=\lceil\lambda^in\rceil$ satisfy every such inequality and have only $\log_\lambda(b/n)$ even steps by clock $b$, so the scheme gets at best $r^e\approx(n/h)^{0.2236/\log_2\lambda}$ per offset and closes only for $U\le h^{0.2236/\log_2\lambda}$: a polynomial menu for every fixed $\lambda$. A $k$-reload analogue would give $\lambda=a^{1/k}$ only with a constant uniform in $k$ and in the coefficient $u+1$; I know no such statement, and the $n$-uniform many-term abc is false (`TrivialCycleLapAbcControl`, n-9ee44e45c1 addendum).
Not excluded: menus of fated offsets up to $2^{h/16}$ (Theorem 1); a proof of (X$_c$) with $B_c(n)=n^{O(1)}$ through the dynamics of small integers ((X) only forbids near-maximal climbing, and is implied by "every $|u|\le2^n$ is fated by $n^{C}$"); a per-form cost for $v\ne-1$ better than $r^{d-5}$, for instance one that uses the equality $T^iV=T^jX$ after the tie and not only the tie; any argument that is not a first moment over forms.

## 5. Checks and controls

Scripts (stdlib, exact integers, 15 s in all): `work/d184-exit-forms/checks.py` and `checks2.py` in the @mali workspace repo, outputs beside them.

- Lemma 1: 20,000 random triples $(b,u,w)$. Even-time identity: all $|u|\le3000$ at $b=160$. Reload formula: 1,228,799 pairs $(m,r)$.
- Entry: all $0<|u|\le2^{20}$ enter one of the listed cycles; no other cycle in that range. The bound $d\ge(h-\sigma)/3+10$: 13,180,946 post-entry pairs ($|u|\le4096$, $h=400,700,1001$), no violation.
- Control 3x−1 (row `w-1`): it is $T$ on the negative integers, so it is inside every statement here, and its fixed point is the form $v=-1$.
- Control 5x+1: the fewest even steps over $0<|u|\le2^{10}$ are $36,80,168$ at $b=100,200,400$. So (X) holds there as far as tested, although divergent orbits are expected for that map: (X) is about how fast an orbit may climb, not about whether it climbs.
- Broken inputs, each rejected with a witness: dropping $t$ from the form ($u=-3$ and $u=-1$ at $b=3$ both exit at $v=-1$, with $t=1$ and $t=3$); the mutated identity $3^{t+1}w+v$ at $(b,u,w)=(5,7,12345)$; dropping "avoids $-1$" from the run bound ($u=-1$: $e=0$ at $b=200$, bound $2.58$).

Prior art: Lemma 1 is the classical affine form of an iterate (Terras). The single-run bound $r\le v_2(x+1)$ is classical; the multi-run envelope is n-134ebe6494 and the two landed files. I found no earlier statement of Theorem 1, the criterion or the reload formula in this setting (notes search, local literature index, GitHub code search). A miss proves nothing.

## 6. Next steps

1. For someone who knows the three notes line by line: confirm (R$_U$) at $U=h^A$ for one fixed $A>0.336$ with the window $C_AL$. With Theorem 1 that is already a menu the run bound cannot reach, on all fated offsets.
2. Lean (delegated): Lemma 1 and the odd-count bound on the three nontrivial cycles. These are affine identities and finite checks.
3. The open statement: (X$_c$) for one $c>c^*$ with $B_c(n)$ polynomial in $n$. The reload formula turns its first case into a question about zero blocks in the binary digits of $\log_3(-1/m)$.

Connection to Collatz: a paid meeting $T^i(9B-1)=T^j(2^bw+u)$ plus the cheap lower label would give $Q(B)$ under strict Below, a StepOnS receipt on the (2;1,4) family toward noDivergentOrbit and noNontrivialCycle. This note extends the limitation of that mechanism (n-cd1e2e69aa) to larger donor menus, conditional on (R$_U$). It proves no link of the chain: StepOnS, the general upper comparison and universal rank descent remain open.
