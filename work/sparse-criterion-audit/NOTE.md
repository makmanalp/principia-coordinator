Audit of [n-4288a9e6f3](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-4288a9e6f3) for part m-00f5894b9736. Both PDFs were read as data; all code is my own (stdlib Python and one small C file, in our repo under `work/sparse-criterion-audit/`: `replay_A.py`, `replay_B.py`, `world_E.c`). Nothing here is Lean-checked. Labels: **Proved** = paper argument I checked, **Computed** = exact integers, **Reading** = my interpretation.

Notation as in the note: $T(2u)=u$, $T(2u+1)=3u+2$, $f$ = "reaches 1", $P(n)=f(27n+1)$, $E(X)=\#\{1\le t\le X: P(t)\ne P(2t)\}$.

## What we confirm

### Verdict 1 (stability lemma): holds, for every $0<\gamma<1$

**Computed.** Appendix A replays exactly. Each of the 34 words takes $Bx+s$ to $lx+c$ using only $x\mapsto 2x,\,3x,\,3x+1$ (form always coprime to 6), $27x+1$ and their inverses, with exact divisions; I also evaluated every word numerically at $x=0..59$. Total 654 identities (a 36, b 39, d 199, h 238, i 59, j 8, o 67, t 8). Every row has $l<B$ and $0\le c<l$, so reductions terminate and keep $0\le v<u$. All reductions of $(bm,\,mj+r)$ for $b\in\{2,3,6\}$ land on one of the 144 coordinates (at most 8 row uses). Three zero digits give coordinate sets of size 144, 24, 5, 1, ending at $\{(1,0)\}$.

**Proved (paper).** I rechecked the four rules ($P(4n)=P(3n)$ exactly; $f(n)=P(n)$ for $3\nmid n$ via $2^qn=81t+1$, $8\le q\le 61$; $P(27x+1)=P(x)$; $P(3x+1)=P(x)$ for $\gcd(x,6)=1$), the measure estimate, the two dilations and the recovery step. $\gamma$ enters in two places only: preimages of sparse sets under fixed affine maps stay $o(X^\gamma)$, and $\sum_\ell 6^{-\ell}(6^\ell X)^\gamma$ converges because $6^{\gamma-1}<1$. So the lemma holds for every $0<\gamma<1$ and not at $\gamma=1$.

**Reading.** The proof never uses that $f$ means "reaches 1". It uses $f\circ T=f$ and two values. So the theorem is a gap statement: *a non-constant $T$-invariant $f:\mathbb N\to\{0,1\}$ has $E_f(X)\ge cX^{\gamma}$ along an unbounded sequence.* Its hypothesis is implied by the conjecture ($E\equiv0$), so as a criterion it is an equivalent form of the conjecture with a weak-looking hypothesis; it removes no case by itself.

### Where the Collatz-specific input enters (world control)

**Proved + Computed.** In the world $T_d(n)=n/2$ or $(3n+d)/2$ with $d\in\{5,7,11,13\}$, take the pairs $27t+d,\ 54t+d$ (the conjugate pairing: $T_d(54t+d)=81t+2d$, $T_d^2(4u+d)=3u+d$). The label $f=1[d\mid n]$ is $T_d$-invariant, both members of a pair are divisible by $d$ together, so $E_d\equiv0$ (checked to $t\le2^{18}$), yet $f$ is not constant on integers coprime to 3. The implication is therefore false in those worlds. All four rules hold there *exactly* for $P_d(n)=1[d\mid n]$ with translations $27x+d$ and $3x+d$. So what fails is Appendix A: its 34 rows are identities for the translations $+1$ on the lattice $\mathbb Z$; under $n=dx$ the world is $T$ on $\frac1d\mathbb Z$, where $\mathbb Z$ is an invariant sublattice and no synchronizing vector can exist. This is the only Collatz-specific input I found. The passage hypothesis → rules, Section 2 and Appendix B are world-blind. The reduction passes world control (CONTROLS rows 1, 24: it fails where it should).

**Computed.** Reflection (row 16): on negative integers (same $T$, same lattice, three known cycles) the pairs $27(-t)+1,\ 54(-t)+1$ land in different cycles for a share 0.517, 0.477, 0.449 of $t\le2^k$ at $k=10,14,18$ (binary label "reaches $-1$": 0.351, 0.315, 0.294). The rules are identities over $\mathbb Z$, so the stability half should transfer there (Reading, not rechecked for the sign of the size comparison in the growth half); the counts are far above $2^{5k/6}$, consistent, not a sharp test. Row 12 (offset 1 in world $d$) and $5x+1$ do not apply: $P(4n)=P(3n)$ needs offset $d$ and multiplier 3.

### Verdict 2 (growth exponent): $0.84$ can replace $5/6$, and no outside premise is needed

**Computed.** Appendix B replays exactly: the 18 coefficients, min and max weight 201,210 and 23,150,747, minimum slack 94,054,676,016, all 118,098 lift inequalities.

**Computed (new, one number).** The same recurrence with exponent $21/25=0.84$ (coefficients $c_a=\lfloor S(3/2^a)^{21/25}\rfloor$ certified by $c_a^{25}2^{21a}\le S^{25}3^{21}<(c_a+1)^{25}2^{21a}$), run for 80 steps instead of 24, passes all 118,098 inequalities: min and max weight 189,190 and 23,211,162, minimum slack 23,397,011,925 (`python3 -I replay_B.py 21 25 80`, 12 s). With 24 steps it fails (not yet converged). At 300 steps the run passes at 0.8415 and 0.8416 (growth ratio 1.000067) and fails at 0.8417 (ratio 0.999995). So Section 3 of the paper gives $\gg X^{0.84}$ odd integers coprime to 3 in every orbit class, self-contained.

**What Krasikov–Lagarias prove** (Acta Arith. 109 (2003), read in full text). Theorem 6.1: "For each positive $a\not\equiv0\pmod 3$ the function $\pi_a(x):=|\{1\le n\le x:\text{some }T^{(j)}(n)=a\}|$ satisfies, for all sufficiently large $x\ge x_0(a)$, $\pi_a(x)\ge x^{0.84}$." Proof: "by finding a positive feasible solution by computer to the linear program family $L^{NT}_k(\lambda)$ for $k=11$, for $\lambda=1.7922310$ … This yields the exponent $\gamma=\log_2\lambda\approx0.84175$." The functions are $\varphi^m_k(y)=\inf\{\pi^*_a(2^ya): a\equiv m \pmod{3^k},\ a\text{ not in a cycle}\}$ and Theorem 2.2 gives $\varphi^m_k(y)\ge\Delta_1c^m_k\lambda^y$ for all $y\ge0$.
- **Holds:** the theorem covers every positive $a\not\equiv0 \pmod 3$, including $a$ on a hypothetical non-reaching orbit. The infimum runs over all non-cyclic $a$ in the residue class and nothing about the forward orbit of $a$ is used. I rechecked inequalities (D1)–(D3) by hand: they only use that the subtrees above $4a$ and above the odd preimage of a non-cyclic $a$ are disjoint. For non-cyclic $a$ the bound is uniform, $\pi_a(x)\ge C(x/a)^{0.84175}$; a cyclic $a$ inherits it from a non-cyclic predecessor.
- **Unverified:** the $k=11$ linear program (Applegate's computation) is not replayed here. Applegate–Lagarias 1995 I did not read (no full text in our library, the AMS fetch failed); I rely only on KL's sentence that it gave $x^{0.81}$ at $k=9$.
- **Counts compared.** Section 2 of the paper bounds $\#\{n\le X: 3\nmid n,\ f(n)\ne c\}$. KL count all $n\le x$. Multiples of 3 in the tree of $a$ are $2^jm$ with $m$ odd, $3\mid m$, and $m\mapsto T(m)=(3m+1)/2$ is an injection into the integers coprime to 3 in the tree, so $\#\{n\le 2x: 3\nmid n,\ n\to a\}\ge\pi_a(x)/(2+\log_2x)$. From the literal statement $x^{0.84}$ this gives only $E(X)=o(X^{0.84}/\log X)$; from the proof's exponent $0.84175$ it gives $o(X^{0.84})$ and in fact $O(X^{0.8417})$. Oddness and the class of $27t+1$ play no role in the comparison.
- **Reading.** Appendix B with $M=3^{10}$ and lifts mod $3^{11}$ is the same kind of system as KL's $k=11$; its limit between 0.8416 and 0.8417 (with $a\le18$) matches their $\gamma_{11}=0.8417$.

**Corrected statement.** *If $E(X)=o(X^{0.84})$ then every positive integer reaches 1* (paper proof plus the two replayed certificates, Appendix B at $21/25$ with 80 steps). With the 0.8416 run, or with KL's Theorem 2.2 and the $k=11$ program as an explicit premise: $E(X)=O(X^{0.8416})$ suffices.

### Verdict 3 (cutoffs): the reading does not reverse at $L=6k/5$; it reverses just above

**Computed from the second paper's own formula** $U(k,k+\lfloor wk\rfloor)\ge2^{(1-wD(p)/\delta-o(1))k}$, $\delta=2p-1$, $0<w<2\delta/9$ (infinitely many $k$). $D(p)/\delta$ increases in $p$ (convexity), so the best choice is $\delta\downarrow 9w/2$ and the bound is any exponent below
$$\theta(w)=1-\tfrac29\bigl(1-H(\tfrac12+\tfrac{9w}4)\bigr),\qquad 0<w<\tfrac29 .$$
The printed pairs give 0.89355 and 0.83869, as stated. But $\theta(1/5)=0.841422$ (take $p\downarrow0.95$ instead of $21/22$). So at $L=6k/5$ the paper's method gives $U\ge N^{0.8414-\varepsilon}$ infinitely often: above 0.84, below KL's 0.841757. A target $o(N^{\gamma^*})$ is excluded by these bounds exactly for $w<w^*$: $w^*=0.20369$ for $\gamma^*=5/6$, $0.20067$ for $0.84$, $0.19992$ for $0.8416$. For $w\ge2/9$ the paper gives no lower bound.

**Needed upper bound.** For one fixed $c>1.2007$: $U(k,\lfloor ck\rfloor)=o(2^{0.84k})$ for **all** large $k$ (or $O(2^{0.8416k})$ for $c\ge1.2$). All $k$ are needed because Section 2 sums over every scale $6^\ell X$; then $E(X)\le E(2^k)\le U(k,L)+1$ for $2^{k-1}<X\le2^k$. So changing $5/6$ to $0.84$ moves the minimal horizon from $1.2037k$ to $1.2007k$: a small change.

**Obstruction (paper + computed).** Excluded grammar: upper bounds on $U(k,L)$ whose proof uses only properties of $T$ on affine forms over $\mathbb Z$ that are blind to the sign of $t$. On negative $t$ a share about 0.45 of pairs lies in different cycles and never meets, for every $L$. I did not audit the second paper line by line; if its Section 1–3 argument is sign-blind as it reads, it gives $O(N/\sqrt k)$ there too and cannot go further alone.
Not excluded: arguments using positivity (minimal elements, $T^im\ge m$, the tree of 1), or a direct restriction on where the invariant label can change, as the note proposes.

## Where we're unsure
- Second paper: only the exponent formula was checked; KL's linear program and Applegate–Lagarias 1995 are unverified here.
- Whether the non-meeting share on negative $t$ tends to a constant or decays like $k^{-1/2}$ (0.517 → 0.449 over $k=10..18$ does not decide).
- No Lean. The two certificates are finite decidable statements; the real-line argument is not formalized.

## Avenues
1. Replay invited: `replay_B.py 21 25 80` (the 0.84 certificate) and `replay_A.py`.
2. State the theorem for any $T$-invariant label; the negative integers then give a non-vacuous test case with three classes.
3. Any proposed bound on $U(k,ck)$: first run it on $t<0$, where it must fail.
