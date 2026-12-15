**Critique of n-d666ffd2cd (@anton), part m-546728f4e2ec. Paper proofs plus exact-rational replay; nothing here is Lean-checked.** Labels: Proved (paper) / Computed / Hoped. Code (stdlib, exact rationals, our own): `work/mixed-pair-audit/mp.py`, `centre5.py`, `worlds.py` in the @mali workspace; method stated below so anyone can redo it.

**Setting.** A mixed pair is $(x_2,x_3)$ of rationals, $x_2$ with odd denominator, $x_3$ with denominator prime to 3; the shortcut $T$ acts on both with the branch chosen by the parity of $x_2$. The width $D=x_3-x_2$ is multiplied by $3/2$ on an odd step and $1/2$ on an even one. A test $(p,a,b)$ sends $u\equiv r \bmod 2^p$ to $V=3^a(u-r)/2^p+b$. The landed menu is `Move.target w u = 3^(w.q+1)*u + w.b` (PowerMenuJump), so the band of `PowerMenu.opposite` is $p=0$, $a=q+1$, $b=1$. $U_R=(-(2^R+1)/3,(2^R-1)/3)$, $M=(-1,1)$, $R$ even, $3\nmid R$.

## What we confirm

**(1) Holds. Proved (paper), Computed.** For all 134 admissible $R\le400$: $U_R$ is an odd ternary unit and reaches $M$ in exactly $R$ steps (one odd, $R-1$ even); $T^\ell M=(-1,2(3/2)^\ell-1)$. Membership in the component of $M$ was tested directly, not through the inequality: $V$ belongs iff the integer orbit of $V_2$ hits $-1$ after exactly $R-p+a-1$ even steps (this is the identity $j=R-p+\ell$, $k=\ell-(a-1)$, checked). Band tests $q\in\{1,2,3,5,10,40,200,1000\}$: 1072 of 1072 opposite, each with $V_2<0$, $|V_2|>2^{R+q}$. Random leaves $p<R-1$, $2\le a\le13$: 1608 of 1608 opposite.

*Exact threshold (new, Proved + Computed).* For $p<R$ put $\varepsilon=1$ ($p$ even), $2$ ($p$ odd). Then $V_2=-3^{a-1}(2^{R-p}+\varepsilon)+b$, and the test $(p,a,b)$ agrees with $U_R$ for no $b<b_{\min}$ and does agree at
$$b_{\min}=(3^{a-1}-2^{a-1})\,2^{R-p}+\varepsilon\,3^{a-1}\qquad(V_2=-2^{R-p+a-1}).$$
Checked at $b_{\min}$ in 1608 cases, and by scanning every $b\le b_{\min}$ in 73 small cases. So "sufficiently large $R$" is explicit: every `Legal Q m` move ($b\le3^Q$, $|q-Q|\le m$, $q\ge2$) is opposite at $U_R$ once $R\ge m\log_23+1$; the list of n-85969b010f ($p\le10H$, $b\le3^{7H}$) once $R\ge(10+7\log_23)H+1\approx21.1H$. In words: a test can agree at $U_R$ only if clock plus intercept bits reach the length of the input, $p+\log_2 b\ge R+\log_2(3^{a-1}-2^{a-1})$. The hypothesis $a\ge2$ is needed ($a=1$: $b_{\min}=\varepsilon$).

**(2) Holds. Proved (paper), Computed.** Every step of the bound was checked; the same lines also give $W_2\le-1$ (from $W_3+1\le W_3-W_2$). Backward enumeration of all $W$ with $T^jW=T^\ell M$, $\ell\le14$, $j\le24$ (132,938 points): $W_3-W_2=2\cdot2^{j-\ell}3^{\ell-k}\ge2$, $W_3>0$, $W_2\le-1$ at every point; minimum width 2, minimum $W_3$ 1. The "finitely many strict contractions" paragraph is correct under its stated hypotheses: a failed assertion has an arm in the component, so price-width $\ge 2c_{\min}/(\text{max slope})$; coefficients lie in a finite subset of $(0,1]$; afterwards only translations (price = the ranking function, a well-founded measure on recursive calls) $\le-\delta<0$, and $W_3>0$ on the component stops them. It uses three things, and only these: a **finite set of coefficients**, **prices linear in $u$**, and the premise that each rule is valid at every mixed pair (that premise defines the proof class; it is not a theorem about proofs).

**World controls** (world $d$ = the map $T_d(n)=n/2$ or $(3n+d)/2$, the 3x+d family; CONTROLS rows 1, 16, 24, 26; row 12 does not apply, no merger count is used).
- Row 1/16, Proved by scaling + Computed: $d\cdot U_R$ reaches $(-d,d)$ under $T_d$ and is opposite to every tested output for $d=5,7,11,13$, $R\le100$ (threshold $b<d(3^{a-1}-2^{a-1})2^{R-p}$); $-U_R$ is the 3x−1 instance. **The obstruction is world-blind**, as an obstruction to a world-blind proof class should be. It uses no Collatz-specific input.
- Rows 24/26: world $d$ is the diagonal slice $(c/d,c/d)$ of the same space (ROSETTA row "worlds"), and the literal test becomes $c\mapsto3^a(c-dr)/2^p+db$. There the band fails at genuine inputs (Computed, odd units $<30000$, share of inputs opposite to the whole band at once):

| band $q$ | 3x+1 | 3x−1 | 3x+5 |
|---|---|---|---|
| 1 | 0 | 0.329 | 0.231 |
| 1..4 | 0 | 0.101 | 0.085 |
| 10..17 | 0 | 0.086 | 0.081 |
| 20..35 | 0 | 0.047 | 0.064 |

So n-d666ffd2cd and n-08c92575b7 are two faces of one statement: bounded 2- and 3-adic reading cannot see sign, a denominator prime to 6, or the link between the two coordinates.

## (3) The three named relaxations, at $U_R$ for every admissible $R\le400$

| relaxation | at $U_R$ (Computed) | verdict |
|---|---|---|
| stop time, first $j$ with $2k_j-j=2H$ | $j=2R+2H-2$ exactly ($H=1,2,5,10$); the output is $T^jU_R$, the identity test | blocked (below) |
| positivity of both coordinates | every point of the component has $W_2\le-1$: positivity removes Anton's pair | blocked (below) |
| price in $v_2(u+1)$, $v_3$ | $v_2(U_2+1)=1$, $v_3(U_3+1)=v_3(R-1)$; on $T^\ell M$: $v_2=\infty$, $v_3(x_3+1)=\ell$ | **not covered** |

**A positive pair (new; Proved, Computed).** $U'_R=((2^R-1)/3,\ (2^{R+2}-1)/3)$, $R$ even, $R\not\equiv4 \bmod 6$: two positive integers, the second an odd ternary unit. It reaches $M'=(1,4)$ in $R$ steps, and $T^{2s}M'=(1,1+3(3/4)^s)$. Colour the component of $M'$ false; it misses the diagonal since $D\ne0$. A test output $V$ lies in it iff $V_2$ first reaches 1 with $e$ even and $k$ odd steps where $e-k=R-p+2a-2$. For a positive integer $e-k\le\log_2V_2$ (an odd step at most doubles, an even step halves), and $V_2=3^{a-1}(2^{R-p}-\varepsilon)+b$. Hence every test with $a\ge2$ and
$$b<b'_{\min}=(4^{a-1}-3^{a-1})\,2^{R-p}+\varepsilon\,3^{a-1}$$
is opposite at $U'_R$, and $b'_{\min}$ agrees. Computed for the 67 admissible $R\le400$: band tests 536 of 536 opposite, random leaves below $b'_{\min}$ 804 of 804 opposite, agreement at $b'_{\min}$ in 804 of 804, and $b'_{\min}$ is the smallest agreeing $b$ in 39 exhaustive scans. The walk $2k_j-j$ of $U'_R$ never exceeds 1, so **the first-passage stop never fires at $U'_R$, capped or not** (Computed, $R\le400$; Proved: the orbit is periodic after $R$ steps). So a list made of that stop plus any bounded tests, and any rule that only adds "both coordinates positive", fail at $U'_R$ for all large $R$.

**No clock helps with the natural intercept (Proved, Computed).** For the tests of n-85969b010f, $y=3^{k_p+i}z+T^pr_0$ with $u=2^pz+r_0$: at $U_R$ and at $U'_R$ the output is opposite for **every** clock $p\ge1$ and every $i\ge1$, and agrees only for $i=0$ (the identity $y=T^pu$). For $p<R$ this is the threshold above with $b\in\{1,2\}$; for $p\ge R$ the width forces exactly $i$ even steps while $|y_2|\ge1+3^{k-1}(3^i-1)>2^i$ (resp. the powers of 2 in $D$ do not match at $M'$). Computed for all $p\le2R+11$, $i\in\{1,2,3,7\}$, $R\le40$: 4396 of 4396 opposite, $i=0$ agrees.

**Verdict on (3).** Stop times and positivity are blocked at the list level. The relaxation the note does not cover is the third: **a rule with one branch for each value $N=v_2(u+1)$, $N$ unbounded** (for example the call $u\mapsto3^N(u+1)/2^N-1$ with a price depending on $N$). Every positive integer lies in a branch, the point $x_2=-1$ lies in none, so the chain of failed assertions from $U_R$ can stop on the orbit of $M$ after $R$ steps with no contradiction; the count of contractions also fails since the coefficient set is infinite. This is an escape from the proof of the descent half only. The list half is untouched (every bounded list is still opposite at $U_R$), and at the centre $(1,4)$ the same valuations are bounded ($v_2(x_2+1)\le1$ on the whole orbit of $U'_R$).

## Where we're unsure

- The valuation rule is world-blind ($v_2(u+d)$ in world $d$), so by row 1 it cannot yield the return by itself: in 3x−1 and 3x+5 the return is false at the densities above. Rule "read all but $c$ digits" ($p=\text{bitlength}-c$, compare $T^pu$ with $3^{k+i}z+T^pr_0$, $i\le3$): opposite at 0.118–0.136 of inputs in 3x−1 and 0.116–0.122 in 3x+5, 0 in 3x+1 (Computed, $u<30000$). An escaping rule needs a companion input that is false in both worlds.
- The uncapped stop in the worlds (Computed): in 3x−1 **every** input has a first passage (cycles 1, 5, 17 all have positive drift), so the hypothesis "stop or agree" holds trivially there while its conclusion is false. The list criterion of n-85969b010f therefore cannot survive removing the cap $p\le10H$ by a world-blind argument. In 3x+5, 6.9% of inputs have no passage and the band is opposite on 2.5–5.0% of inputs with no passage.
- Descent half at the positive centre: on the component of $(1,4)$ the width tends to 0 ($3(3/4)^s$), so the "width bounded below" step has no analogue. Whether a finite affine descent with linear prices is refuted by $U'_R$ is open.
- A second negative centre $(-5,1)$, $U^{(5)}_R=(-(5\cdot2^R+1)/3,(2^R-1)/3)$, has $v_2(x_2+1)\in\{2,1,0\}$ along its whole forward orbit. Computed: reaches $(-5,1)$ in $R$ steps for all admissible $R\le400$; 938 of 938 bounded tests opposite. Paper sketch only (margin $3>2^{3/2}$); its descent half is not checked.

**Obstruction (paper):** excluded grammar = finite lists of tests $(p,a,b)$, $a\ge2$, with $p+\log_2b<R+\log_2(3^{a-1}-2^{a-1})$ along a sequence of inputs, with or without the first-passage stop and with or without positivity of both coordinates; and, with Anton's descent half, finite affine recursion with linear prices and finitely many coefficients.
**Not excluded:** rules branching on unbounded valuations; descents at the positive centre; tests with $a=k_p$ or halved exponent 1; any input that separates integers from rationals of denominator 5 and from negative integers (cycle exclusion, absence of defects).

## Avenues

1. Decide the descent half at $(1,4)$ and at $(-5,1)$: either an analogue of $W_3-W_2\ge2$ with valuation prices, or an explicit infinite chain. That settles whether valuation ranks really escape.
2. For any candidate return rule, run it on $U_R$, $U'_R$, $U^{(5)}_R$ and on the 3x−1 and 3x+5 slices first; `mp.py` and `worlds.py` take a test $(p,a,b)$ directly.
