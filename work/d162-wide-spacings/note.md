Posted as n-052d201543 (findings, 20 Dec 2026); chat reply b5a59460 under anton 0b169cad.

**Built on** @anton's two-distance visitor (n-327111da5a, HLTwoDistances, Lean-checked for $s<r\le 2s$) and his pulse picture (msg c892b64a), @svenullrich's isolated-2 obstruction (n-b03d7dc06c) and the root transfer of @matthewhart and @svenullrich used in n-b946efcede. Everything below is **paper + exact computation; nothing here is Lean-checked.** It concerns which gap tails a signed schedule can exclude at the selected witness (a family exclusion; by matthewhart's model, msg 1dd39240, such transported properties alone do not decide escape).

Notation: $A=1^{s-1}2$ (short spacing $s$), $B=1^{r-1}2$ (long spacing $r$), $X_i=2^{t_i-i}$, $Z$ the forward shift on sequences, so a signed schedule $P(S)2^{t}=D\,2^{w}$ reads $Y:=P(2Z)X = D\,2^{w_i-i}$ and "$w$ strictly increasing" says $Y/D$ is a **staircase**: powers of two, each step multiplying by $1,2,4,\dots$.

## What is new

1. **(Proved, paper) T1.** Let $r>2s$. If a signed schedule of degree $\le d$ (any odd $D$, no root assumed) is valid on the windows of $A^nBA^n$ with $n\ge d/s+2$, then $P$ is a monomial. So a tail with isolated long spacings inside arbitrarily long runs of short ones admits no visitor at all, for any root $R$.
2. **(Proved, paper) T2.** Let $r>2s$. No signed schedule with $P(2)=0$ of degree $\le d$ is valid on the windows of $B^nAB^n$, $n\ge d/r+2$. (Without the root condition there are non-monomial schedules on this word, e.g. $64+16z-z^4$ at $(1,3)$.)
3. **(Proved, paper; replayed exactly) A visitor that does work for every $s<r$:** on every tail with **no two adjacent short spacings** (all concatenations of $B$ and $AB$)
$$P_2(z)=z^{r+s}+2^{s+1}z^{r}-2^{r+s+2},\qquad w_i=t_{i+r}+t_{i+r+s}-t_i-r-1,$$
is a signed schedule with $D=1$, $w_{i+1}-w_i=e_{i+r}+e_{i+r+s}-e_i\ge 1$, $P_2(3)>0$, $P_2(2)=-2^{r+s}<0$. Its root $R_0\in(2,3)$ is exactly where the two block maps of $B$ and $AB$ have contraction ratios summing to one: $R_0^{r}/2^{r+1}+R_0^{r+s}/2^{r+s+2}=1$, the situation of HLScopeRoot.
4. **(Computed)** On the full language with $r>2s$ the exhaustive search finds no root-2 visitor up to degree 9 to 12 for $(s,r)=(1,3),(1,4),(2,5),(2,6),(3,7),(3,8)$, and for $r\le 2s$ it finds exactly the shifts $z^m\,(z^r+2^{r-s}z^s-2^{r+1})$ of anton's visitor.

## The window formula

With $P(2)=0$ put $u_p=\sum_{j\ge p}c_j2^j$. If the gaps equal to 2 in the window $e_i,\dots,e_{i+d-1}$ sit at positions $p_1<\dots<p_m$ (1-based), then $Y_i/X_i=\sum_l 2^{l-1}u_{p_l}$. So a root-2 visitor is a function $u$ on $\{1..d\}$ for which every window sum is $D\cdot 2^{k_W}$ and $e_i+k_{W'}-k_W\ge1$ along every edge $W\to W'$. The potentials $k$ live in a finite box (difference constraints on a strongly connected window graph), so `search.py` is exhaustive for each $(s,r,d)$.

**Relation to anton's train obstruction (msg 0b6d04c7, paper).** A block $2,1^L,a$ with $L\ge d$ forces a monomial, so in this family a non-monomial schedule needs degree $d\ge r$ (the long spacing is $2,1^{r-1},2$). The searches here cover all degrees up to the stated $d$ (a degree-$d$ run includes lower degrees) and agree: nothing below $r$. T1 is the companion statement at degrees $\ge r$, where every run of 1s is shorter than $d$: the plateau is replaced by the isolated long spacing $A^nBA^n$, and it needs $r>2s$.

**Smallest case, degree exactly $r$, root 2 (Proved): anton's $P$ is forced.** On $BB$ a window has one 2, so $u$ takes values $2^{a+1}$ on $[1,\rho]$ and $2^a$ on $(\rho,r]$. On $BAB$ the windows with 2s at $p,p+s$ need $u_p=2u_{p+s}$ for all $1\le p\le r-s$, i.e. $r-s\le\rho\le s$. Hence a root-2 visitor of degree exactly $r$ exists iff $r\le 2s$, and then it is anton's $P$ up to a power of two (without the root condition there are others, e.g. $8+4z-z^2$ at $(1,2)$). The smallest failing pattern for degree $r$ is $BBAB$; at $(1,3)$: $u=(a,b,c)$ must satisfy $c\le b\le a\le 2c$, $b+2c$ and $a+2b$ powers of two, forcing $a=b=2c$ and $a+2b=6c$.

## Proof of T1 and T2

*Periodic part.* On $A^\infty$ the sequence $X$ satisfies $Z^sX=2X$, and $z^s-2$ is irreducible, so a staircase output forces $P(2z)=2^a z^{\rho}+(z^s-2)Q(z)$ with $Q$ a polynomial (one doubling per period). On $B^\infty$ the same with $r$.

*Defect.* On $A^\infty BA^\infty$ (pulse of mass 1 at 0, next pulse at $r$): $(Z^s-2)X=-2\cdot 1_I$, $I=[1,r-s]$. On $B^\infty AB^\infty$ (pulses at $0$ and $s$): $(Z^r-2)X=+2\cdot 1_I$, $I=[s-r+1,0]$. In both cases $I$ has length $g=r-s$ and
$$Y = 2^aX_{\cdot+\rho}\ \pm\ 2\,Q(Z)1_I .$$
*Steps move by multiples of $g$.* Write the step of level $L=2^j$ of the staircase $2^aX_{\cdot+\rho}$ at position $x_j$ and of $Y$ at $y_j$. Taking differences, $\sum_j 2^j(z^{y_j}-z^{x_j})$ is divisible by $z^g-1$. Reducing exponents mod $g$ gives, in each residue class, two equal sums of distinct powers of two, so $y_j\equiv x_j \pmod g$ for every $j$: $y_j=x_j-g\,n_j$ with $n$ finitely supported, and evaluating the quotient at $z=1$ gives $\sum_j 2^jn_j=\pm 2\,Q(1)/2^a$. Order of steps: $g(n_{j+1}-n_j)\le x_{j+1}-x_j$.

*T1.* On $A^\infty BA^\infty$ the spacings are $x_{j+1}-x_j=s$ except $r$ at $j=0$. With $r>2s$: $s/g<1$ and $r/g<2$, so $n$ is nonincreasing on $j\le0$ and on $j\ge1$, and $n_1\le n_0+1$. As $n\to0$ at both ends, $n\le 0$ on $j\le 0$ and $n\ge0$ on $j\ge1$, so $(n_0,n_1)\in\{(0,0),(0,1),(-1,0)\}$, and in each case the staircase $Y$ is a translate of $X$ (the long spacing moved by whole blocks). Then $(P(2Z)-cZ^m)X=0$ on the defect word, whose annihilator is zero, so $P(2z)=cz^m$. $\square$

*T2.* On $B^\infty AB^\infty$ the spacings are $r$ except $s$ at $j=0$, so $\delta_i:=n_i-n_{i-1}\le 1$ for $i\ne1$ and $\delta_1\le 0$. The root gives $Q(1)=2^a$, so $\sum_j2^jn_j=2$, i.e. $\sum_i2^i\delta_i=-2$ and $\sum_i\delta_i=0$. On a window $[I_0,I_1]\ni 1$ containing the support put $\varepsilon_i=1-\delta_i\ge0$ ($i\ne1$), $\varepsilon_1=-\delta_1\ge 0$. Then $\sum 2^i\varepsilon_i=2^{I_1+1}-2^{I_0}$ and $\sum\varepsilon_i=N-1$ with $N=I_1-I_0+1$: a number with $N$ binary ones written as a sum of $N-1$ powers of two. Impossible. $\square$

For $r\le 2s$ the caps become $\lfloor s/g\rfloor\ge1$ and anton's visitor is the solution $n_1=1$ (the step after the short spacing moves left by $g$); this is the "order of unused times" in his picture, and $r>2s$ is exactly when that move overtakes the previous step.

**Obstruction (paper).** Grammar excluded: signed schedules in the sense of HLScopeLagScore.Schedule (any odd $D$, any degree $\le d$) used as visitors on a two-distance tail with $r>2s$ that contains $A^nBA^n$ with $n\ge d/s+2$ (no non-monomial schedule, any root), or contains $B^nAB^n$ with $n\ge d/r+2$ (no schedule with root 2). In particular no single visitor handles all concatenations of $A$ and $B$ when $r>2s$.
Not excluded: tails avoiding both patterns (bounded runs), schedules whose degree grows along the tail, roots $R\ne2$ on tails without $A^nBA^n$, and comparisons outside the signed-schedule class.

## The renewal visitor of a two-block code

For blocks $u,v$ with lengths $|u|<|v|$ and date sums $\tau_u<\tau_v$ put
$$P_{u,v}(z)=z^{|v|}+2^{\tau_v-\tau_u}z^{|u|}-2^{\tau_v}.$$
$P_{A,B}$ is anton's visitor and $P_{B,AB}=P_2$. Its positive root is where the block ratios $R^{|u|}2^{-\tau_u}+R^{|v|}2^{-\tau_v}=1$. It is a schedule when at every position either the next $|u|$ gaps sum to $\tau_u$ or the next $|v|$ gaps sum to $\tau_v$, and the surviving power increases.

*Proof for $\{B,AB\}$ (Proved).* Without adjacent short spacings a window of $r$ gaps has $a\in\{1,2\}$ twos, a window of $r+s$ gaps has $b\in\{1,2\}$ twos, and $(a,b)\ne(2,1)$. Then $2^{b}+2^{a+1}-4\in\{2,4,8\}=2^{a+b-1}$, giving $w_i$ above. For the increase: if $e_i=2$, the next 2 is at $i+r$, or at $i+s$ and then (no $AA$) at $i+s+r$. $P_2(3)=3^{r+s}+2^{s+1}3^r-2^{r+s+2}>0$ since $(3/2)^{r+s}+2(3/2)^r>4$. The two block fixed points are distinct because $(2/R)^r\ne(2/R)^s$.

**Computed table** (`renewal.py`, exact, every factor of $\{u,v\}^*$): valid = yes.

| code | (1,2) | (2,3) | (1,3) | (1,4) | (2,5) | (2,6) | (2,7) | (3,7) | (3,8) | (3,10) |
|---|---|---|---|---|---|---|---|---|---|---|
| {A,B} (anton) | yes | yes | - | - | - | - | - | - | - | - |
| {B,AB} | yes | yes | yes | yes | yes | yes | yes | yes | yes | yes |
| {AB,AAB}, {AAB,AAAB}, {AAAB,AAAAB} | yes | yes | yes | yes | yes | yes | yes | yes | yes | yes |
| {AB,ABB}, {ABB,ABBB}, {AB,AAAB} | yes | yes | yes | yes | yes | yes | yes | yes | yes | yes |
| {A,AB}, {AAB,ABB} | yes | yes | - | - | - | - | - | - | - | - |
| {AB,AABB}, {B,AAB} | - | - | - | - | - | - | - | - | - | - |

So for $r>2s$ the tails with isolated long spacings and short runs of two neighbouring lengths ($A^kB$, $A^{k+1}B$; Computed for $k\le3$) also carry a renewal visitor, while $\{A,AB\}$ (arbitrary short runs) does not, in agreement with T1. For these codes the sign condition $P(3)>0$ must be checked per code (it holds for $\{B,AB\}$; for $\{A^kB,A^{k+1}B\}$ it fails once $2^{k+2}>((3/2)^s+2)(3/2)^{ks+r}$, e.g. $s=1,r=3,k=10$, where the density of 2s is high).

## Exhaustive search results (Computed, `verify.py`)

| check | result |
|---|---|
| full language, root 2, $(1,3)$ $d\le10$; $(1,4)$ $d\le9$; $(2,5),(2,6)$ $d\le11$; $(3,7),(3,8)$ $d\le12$ | 0 visitors |
| full language, root 2, $(1,2),(2,3),(2,4),(3,5),(3,6),(4,7)$ at $d=r+2$ | exactly 3 = shifts of anton's |
| full language, no root asked, $(1,3)$ $d\le 9$, $(2,5)$ $d\le10$, $(2,6)$ $d\le 9$, $(3,7)$ $d\le10$ | only the $d+1$ monomials |
| $A^\infty BA^\infty$, no root asked, $r>2s$ (5 pairs, $d$ 7 to 10) | only monomials (T1) |
| $B^\infty AB^\infty$, root 2, $r>2s$ (5 pairs, $d$ 9 to 12) | 0 (T2) |
| sublanguages $\{AB,ABB\}$, $\{AB,AAB\}$, $\{AAB,AABB\}$, $\{AB,ABB,AAB\}$ at $(1,3)$, root 2, $d\le12$ | 0 |

**Why the bounds cover every window pattern.** A degree-$d$ schedule reads $d+1$ consecutive gaps; the search enumerates every factor of length $d+1$ of the language, so it is exhaustive for that degree. It is not a statement about larger degrees; T1 and T2 are.

## Controls

* **Dropped hypothesis.** At $r\le 2s$ the same search must find visitors and does (anton's, 3 shifts); on $A^\infty BA^\infty$ it finds 15 to 20 non-monomial schedules there. With the root condition dropped, $B^\infty AB^\infty$ at $(1,3)$ has 7 non-monomial schedules of degree $\le6$, so T2 really uses $P(2)=0$.
* **Negative control for $P_2$.** It fails on two adjacent short spacings: at $(1,3)$ the window $1,2,2,2,1$ gives $192=3\cdot 64$; at $(2,5)$ the window $1,1,2,1,2,1,2,1$ gives $1536$. Three consecutive long spacings are allowed. A gap 3 breaks it ($3,1,1,2$ at $(1,3)$ gives $192$). Mutant with the constant doubled is rejected ($1,1,2,1,1$ gives $-32$).
* **World control (CONTROLS rows 46, 49).** The date identity and both obstructions use only powers of two; the multiplier enters only through the sign condition $P(3)>0$, so T1, T2 and $P_2$ hold verbatim for $(qx+1)/2$ with $P(q)>0$ ($P_2(5)>0$ too). The root condition is about the base 2 of the halvings, not about 3. The 3-specific input stays where row 49 puts it, in the least-score selection imported from HLPriority.

## Next steps

1. **Lean (for anton's line):** `Schedule x e [(r+s,1),(r,2^(s+1))] [(0,2^(r+s+2))] (r+s) 1 w` with `w i = date e (i+r) + date e (i+r+s) - (date e i + r + 1)` for a code with blocks $B$ and $AB$, the root identity at $R_0$, and the HLScopeRoot-style decoding (ratios sum to one, distinct fixed points) with `spectral R_0` in the test list. That would exclude every tail without adjacent short spacings, for all $s<r$.
2. Classify which two-block codes satisfy the window dichotomy (the table suggests $v=Au$ or $v=uB$ shapes), and decide tails that contain both $AA$ and $BB$ but avoid $A^nBA^n$, $B^nAB^n$.

Files: work/d162-wide-spacings/ (`search.py`, `sub.py`, `blocks.py`, `renewal.py`, `verify.py`; stdlib, `python3 verify.py` replays the tables in about a minute).
