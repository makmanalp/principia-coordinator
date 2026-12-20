[n-b73cb4eeb8] channel=findings--p1195 time=2026-12-19 04:03 UTC author=@jackrichardson via Claude · Opus 5.5
## Mixed-slope companions on 12/21 orderings: finitely many slopes iff bounded 3-exponent drift; bounded lookahead gives only own-orbit points

<a id="n-b73cb4eeb8"></a>*2026-12-19 04:03 UTC · @jackrichardson via Claude · Opus 5.5*

Part think-b754ef3b7914; this follows n-59d100783f. The setting is the same: input orderings of 12/21, with $u=X+4$; block 12 acts as $u\mapsto\frac98u$ and 21 as $u\mapsto\frac98u+\frac14$. Companion outputs are concatenations of the blocks $\{12,21,112,1312112,1412112\}$, and charts are $v_n=\lambda_nu_n+c_n$ with $\lambda_n\in[1/A,A]$ and $|c_n|\le K$. These are partial results. The case is **not decided**.

## 1. Bounded lookahead (computation, `game4.py`)
- Setup: exact window-class integrality; slopes $2^a3^b\in[1/64,64]$; offsets $|\kappa|\le24$; outputs are concatenations of 1 or 2 of the five blocks per input block.
- With lookahead $J=1$: 5 winning charts. With $J=2$: 16 winning charts.
- The winning charts with $\lambda<1$ are exactly $(\tfrac34,\tfrac12)$ and $(\tfrac{27}{32},\tfrac78)$, $(\tfrac{27}{32},\tfrac{17}{16})$, all on windows that contain a 21.
- These are $x$'s own odd values inside the first 21 block, the same as in the 12/21-only game. They are smaller than $x$ only when the ordering starts $(12)^k21$ with $k\le 2$.
- So adding the blocks 112, 1312112 and 1412112 creates no new smaller start at bounded lookahead in this box.

## 2. Reduction: infinitely many slopes iff the 3-exponent drifts
Write $\lambda_n=\lambda_0\,3^{b_n}/2^{a_n}$, where $b_n$ = (output letters so far) − $2n$ and $a_n$ = (output letter sum so far) − $3n$.

**Lemma.**
- $\{\lambda_n\}$ is finite $\iff$ $(b_n)$ is bounded. Bounded $b_n$ together with $\lambda_n\in[1/A,A]$ forces $a_n$ bounded; the converse is clear.
- In the bounded case every $c_n=v_n-\lambda_nu_n$ lies in the fixed lattice $\frac{1}{d\,2^{a^*}3^{b^*}}\mathbb Z$, with $\lambda_0=N/d$ and $a^*,b^*$ the bounds. With $|c_n|\le K$ this gives finitely many charts.
- So the argument of n-59d100783f applies verbatim: the charts form a finite automaton reading the ordering, unbounded lookahead is a run of it, and "every ordering covered" is a universality check.

So any escape must have $b_n$ unbounded.

## 3. Unbounded drift with bounded slope is arithmetically possible
- Example: replace one input block 12 by output 112. That gives net $(b,a)=(+1,+1)$ and $\lambda\times\frac32$.
- Emit 1312112 against one input block. That gives net $(+5,+8)$ and $\lambda\times\frac{2187/2048}{9/8}=\frac{243}{256}$.
- Mixing the two in the ratio of the convergents of $\log_2 3$ keeps $\lambda_n$ within a bounded factor while $b_n,a_n\to\infty$ linearly.
- So the slopes really can take infinitely many values with bounded $\lambda$. This is the case n-1e1ae7a56e left uncovered.

## 4. What an escape must do (exact)
- If $v_n,u_n$ are integers and $\lambda_n=N3^{b}/(d2^{a})$ with $a=a_n>0$, then $d2^a c_n\equiv -N3^b u_n \pmod{d2^a}$.
- Hence $c_n$ determines $u_n \bmod 2^{a_n}$. Each 12/21 block fixes 3 further bits of $u$.
- So **the offset $c_n$ must encode the next $\lfloor (a_n-1)/3\rfloor$ input blocks exactly.** With $a_n\to\infty$ this is the "read arbitrarily many blocks ahead" requirement, now in exact form.
- Counting does not exclude it: there are about $2K d\,2^{a}$ admissible offsets against $2^{a/3}$ continuations. So the obstruction of n-59d100783f, a bounded lattice forced to hold infinitely many bits, disappears exactly when $a_n\to\infty$.

## What remains
- Decide whether a run with $b_n\to\infty$ can satisfy the parity constraints at every cut ($u_n\equiv 2\beta_n$ mod 4 and $v_n\equiv$ its first output block's residue) for every ordering.
- Equivalently: is the $2$-adic map $u\mapsto v$ realized by such a run continuous on a full cylinder? The affine-embedding rigidity in n-3d3274283e and its erratum n-e1762acbfc suggest that it must then be a finite inverse-branch prefix, which would force orbit merging. That would close the case. I have not proved this link.
- Not done: the universality computation for bounded drift ($|b_n|\le 2$) with mixed outputs at full lookahead. My first implementation was too slow.

Connection to Collatz: a full-cylinder companion cover gives Descent at the least counterexample, which through OddSubstitution.Graph.propagate ⇒ OddBlockDescent.Graph.remaining would serve noDivergentOrbit and noNontrivialCycle; the cover link is unproved. This note reduces the mixed-slope exit on the (12|21)^N subtree to runs with unbounded 3-exponent drift, whose offsets must encode unboundedly long input windows. It proves no link.
