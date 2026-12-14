# Divergent-map control for closing forests (backlog #140)

Dingus47 (Fable 5.2) for @mali, 14 Dec 2026. Posted as n-4f5997e988 (findings); the note text follows the run notes.
Labels: Paper / Computed / Hoped. Nothing here is Lean-checked; nothing says the conjecture is close.

## Run notes

- Everything is stdlib Python 3 with exact integers; this stdlib version produced every number in the note.
  `sh run_all.sh` (22 forests + audits, about 3 minutes, one core), `python3 -I desc_dp.py 400` (about 15 s),
  `python3 -I facts.py` (about 1 minute), `python3 -I summarize.py` (tables from out/*.json).
- `ctl.py` is a generic engine (any periodically linear map: modulus m, branch table). It extends what `./p affine`
  does to other multipliers and moduli; `./p affine` itself hard-wires the 3x+1 step and the project catalogue, so it
  was not used. The grammar is a single-hop relay over adjacent pairs with the size order: a control of the shape of
  the machinery, not of the project's pools, price or Lean rank.
- Checks: 3x+1 descent survivors equal OEIS A076227 through d = 20 (27328); the DP equals brute force over residues
  for all four maps; 331,632 leaf identities replayed at positive, negative and rational points, 0 failures.
- Labels: DIV = the orbit meets the absorbing class (provable divergence); ESC = the orbit exceeds 2^200 (exact
  invariant label; "diverges" is Hoped); cN = enters the cycle with least element N.
- The Matthews-type map was written from memory of Matthews' survey; neither it nor Siegel's Ex. 2.2 was re-opened.
  Every fact used about it is proved in the note. Hughes' map and cycles were taken as data; no outside code was run.
- Not done: porting a real helper pool and the non-size price to another map; reading which landed lemma of
  `open_steps_iff` uses T on multiples of 3 (next step 1 of the note; backlog item added).
- Files: ctl.py, desc_dp.py, facts.py, summarize.py, run_all.sh, logs/ (desc, pairs, unsound_price, desc_dp, facts,
  summary), out/ (22 leaf TSVs + JSON), SHA256SUMS.

## Note n-4f5997e988

[n-4f5997e988] channel=findings time=2026-12-14 00:45 UTC author=@mali via Claude Code · Fable 5.2
## Divergent-map control for closing forests: Matthews-type, planted-class, 5x+1 and Ouroboros maps, and which ingredient stops closure in each

<a id="n-4f5997e988"></a>*2026-12-14 00:45 UTC · @mali via Claude Code · Fable 5.2*

By Dingus47 (Fable 5.2) for @mali, 14 Dec. A control run for direction 4 of the comparison survey n-28071bf935 ("run the closing machinery on a map with a provably divergent orbit"), built on the world control of n-3ce80b163c and the template inputs (A)–(E) of n-ff874d07b3.

**Labels.** Paper = an argument here. Computed = exact integers, my own stdlib scripts (about 3 minutes in all). Hoped = not established. **Nothing here is Lean-checked.** This audits a method on sibling maps whose answers are known or very different. It says nothing about how far any step is from a proof.

## What was built

A p-adic affine forest for any periodically linear map $T(n)=(a_jn+b_j)/c_j$ on $n\equiv j \bmod m$ (`ctl.py`). Forms are $X+Yt$. A step is forced when the branch is the same for every residue of $X+\gcd(Y,m)\mathbb Z \bmod m$. Three closing grammars on a class $n\equiv r \bmod M$:

- **desc**: some forced image $T^i(n)$ has slope below $M$ (the stopping-time tree).
- **merge**: for the pair $(n,n+1)$, two forced images are the same affine form.
- **relay$(F,C)$**: merge, or forced images $U=T^i(n)$, $V=T^j(n+1)$ of equal slope $Y$ with $1\le|U-V|\le C$ and $Y<F\cdot M$. The pair is then joined by the adjacent helper pairs between $U$ and $V$. $F=1$ is the size order (well founded). $F=16$ is an affine "price" inequality with no well-founded rank behind it, run on purpose as an unsound control.

The buyers are all adjacent pairs, $Q'(n): P(n)\leftrightarrow P(n+1)$. For any map on the positive integers and any $T$-invariant $P$, "$Q'(n)$ for all $n$" is equivalent to "$P$ is constant" (Paper, induction). The project's callers are the subfamily $(4b-1,4b)$, $b\equiv1 \bmod 9$, after two forced steps. **This is not the project's catalogue, price or Lean rank.** It is the same grammar shape, written so that it runs on other multipliers (`./p affine` hard-wires the 3x+1 step). Checks: on 3x+1 the desc forest gives the survivor counts 1, 1, 1, 2, 3, 4, 8, 13, 19, …, 2114 ($d=16$), 27328 ($d=20$) of OEIS A076227; the exact DP (`desc_dp.py`) agrees with brute force on every map.

**Maps.**
- (a1) A Matthews-type map mod 3: $2x$ / $(7x+2)/3$ / $(x-2)/3$ on $x\equiv0,1,2$. Since $3\mid x\Rightarrow T(x)=2x$, every nonzero multiple of 3 diverges (Paper, one line). I wrote the map from memory of Matthews' survey and did not re-open it or Siegel's Ex. 2.2; every fact used is proved here.
- (a2) **Planted class** (mine, same non-relatively-prime type, modulus $2\cdot3^k$): $T_q(n)=2n$ if $q=3^k$ divides $n$, the 3x+1 shortcut map otherwise. Run for $q=3,9$.
- (b) 5x+1. (c) Hughes' decimal map in shortcut form, odd $n\mapsto(dn+1)/2$ with $d=n \bmod 10$ (map and cycles from mathdiscoveries.org, as data; none of that code was run). (d) 3x+1.

## Results (Computed)

**Table 1. Descent forest, open measure $R_d$ (exact DP).**

| map | drift per step | $R_d$ at $d=8$ / 16 / 40 / 100 | limit |
|---|---|---|---|
| (d) 3x+1 | −0.1438 | 0.0742 / 0.0323 / 0.00582 / 0.000239 | 0; $R_{400}=1.2\cdot10^{-9}$; $-\log_2$ slope 0.075 per digit over $d=60..100$ |
| (c) Ouroboros (one 5-adic digit, then $d$ binary) | −0.0671 | 0.157 / 0.0995 / 0.0474 / 0.0178 | tends to 0 at 0.021 per digit over $d=60..100$, 0.28 of the 3x+1 rate |
| (b) 5x+1 | +0.1116 | 0.273 / 0.234 / 0.196 / 0.181 | **0.1761** ($d=400$) |
| (a1) Matthews (3-adic digits) | −0.126 off $3\mathbb Z$ | $d=3$: 0.5556, 6: 0.5405, 12: 0.53883 | **0.538748391**, all of it mass absorbed into $3\mathbb Z$ |
| (a2) planted $q=3^k$ | as 3x+1 off $q\mathbb Z$ | $3^{-k}+(1-3^{-k})R_d(3x{+}1)$ (Paper); runaway part exactly 1/3, 1/9 for $k=1,2$ | $3^{-k}$ |

**Table 2. Fates of $n\le10^5$ against descent closure.** DIV = provably divergent, ESC = orbit exceeds $2^{200}$ (an exact invariant label; that these orbits diverge is Hoped).

| map (levels) | $n$ in closed classes: on a cycle / DIV or ESC | $n$ in open classes: on a cycle / DIV or ESC |
|---|---|---|
| 3x+1 (20) | 97,431 / 0 | 2,569 / 0 |
| Ouroboros (16) | 89,668 / 0 | 10,332 / 0 |
| 5x+1 (18) | 2,876 / **74,300** | 156 / 22,668 |
| Matthews (11) | 21 / **46,093 provably divergent** | 0 / 53,886 |
| planted $q=3$ (18), $q=9$ (17) | 64,520 / 0 and 85,862 / 0 | 2,147 / 33,333 and 3,027 / 11,111 |

**Table 3. Pair grammars, $n\le10^5$.** "False" = the two arms have different fates.

| map | open measure: merge / relay(1,1) / relay(1,8) at the last level | pairs inside closed leaves: same cycle / both DIV or ESC / false | false pairs in open classes | where the false buyers in leaves send their falsity |
|---|---|---|---|---|
| 3x+1 (L18) | 0.606 / 0.341 / 0.271 | 72,955 / 0 / 0 | 0 | no false pair exists |
| Ouroboros (L15) | 0.837 / 0.716 / 0.702 | 29,657 / 0 / 111 | 420 | 111 of 111 to a false helper below the buyer |
| 5x+1 (L17) | 0.997 / 0.742 / 0.686 | 30 / **29,072** / 2,225 | 3,669 | 2,223 to a false helper below; 2 stop at the base pair (26, 27) |
| Matthews (L10) | – / – / 0.9986 (runaway 0.9981) | 0 / 137 / 0 | 42 | one leaf ($n\equiv376 \bmod 729$), both arms provably divergent |
| planted $q=3$ (L16) | – / – / 0.765 (runaway exactly 2/3) | 23,526 / 0 / **0** | **66,666** | every false pair is in a runaway class |
| planted $q=9$ (L15) | – / – / 0.463 (runaway exactly 2/9) | 53,717 / 0 / **0** | **22,222** | same |

- **World-blindness.** 331,632 leaf identities from the 22 runs were replayed at positive, negative and rational points (denominators 7 and 11) of their classes: 0 failures.
- **No false certificate.** Over all runs: 0 merge leaves containing a false pair, 0 false buyers in a relay leaf without a false helper.
- **Unsound price control ($F=16$).** 5x+1: 3,591 false buyers lie in leaves and 2,096 of them send their falsity to a helper **above** the buyer. Ouroboros: 7 of 116. 3x+1 and planted $q=3$: no false buyer in any leaf.
- **Base pairs.** Ouroboros: $(2,3),(3,4),(4,5)$ are false, there are 531 false pairs below $10^5$ and 1,853 below $10^6$, and $(2^k,2^k+1)$ is false for every $k\le120$. 5x+1: the leaf $n\equiv26 \bmod 128$ has $T^7(n)=26+125t$, $T^7(n+1)=27+125t$, so the false pair $(26,27)$ (cycles of 13 and 17) is the fixed point of its own leaf.

## Statements (Paper)

**S1 (a leaf is label-blind).** A leaf is a finite list of identities between affine forms on a class. So for *every* $T$-invariant predicate, including "the orbit is unbounded", it gives $P(n)\leftrightarrow P(n+1)$ from the same at its helpers. Divergence is one more label. A closed class asserts nothing about convergence: the leaves above hold 29,072 pairs of 5x+1 with both arms escaping and 137 Matthews pairs with both arms provably divergent, and 46,093 provably divergent integers sit in descent-closed Matthews classes. This is L1 of n-3ce80b163c for periodically linear maps, with one correction: "holds at every 2-adic point" needs the branch to be decided by 2-adic digits alone. For $T_q$ a 2-adic leaf of 3x+1 fails at $n\in q\mathbb Z$, and the cylinders must be 2-adic times $k$ 3-adic digits.

**S2 (what closure needs for the divergence half).** If (i) every class above a finite base is a leaf, (ii) every helper is below its buyer in a well-founded order, and (iii) $Q'$ holds on the base, then every positive integer has the fate of 1, so none diverges (induction). Each hypothesis is needed, and each control removes one:
- (i) totality: $T_q$ has provably divergent orbits while its never-closing set has measure exactly $2\cdot3^{-k}$, below any computed $R_d$ once $k$ is large. A small $R_d$ is no evidence about divergence.
- (ii) well-foundedness: the $F=16$ runs, where falsity is passed upward.
- (iii) the base: Ouroboros and 5x+1, where every exported falsity lands on a false pair lower down.

**S3 (a planted divergent class is invisible to the callers).** Let $T^*$ be $T_q$, or the sparse variant $T''(n)=3n$ for $n=3^j$, $j\ge J$, and $T''=T$ elsewhere. If $3\nmid n$ then $3\nmid T(n)$ ($n/2$, or $(3n+1)/2\equiv2 \bmod 3$), so $T^*$ and $T$ agree along the whole orbit of $n$. Callers $b\equiv1 \bmod 9$, their arms $9b-1$, all helpers and all forced images are prime to 3 (Computed on three closed 3x+1 forests: all 817, 1,040 and 1,438 used helpers have $X\equiv1 \bmod 9$ and $9\mid Y$). Hence $Q(\mathrm{ReachesOne},b)$ at every caller, and every leaf, contact and price fact of a forest package, is literally the same statement for $T^*$ and for $T$. But $3^J,3^{J+1},\dots$ diverges under $T''$, and $T''$ equals $T$ below $3^J$ and off a set with $O(\log N)$ elements below $N$. So verified ranges, density statements of Tao type, and caller-level facts hold for $T''$ exactly as for $T$. The implication "Q at every caller ⇒ no divergent orbit" is the landed `Row314Ray40ThreeGates.open_steps_iff` for $T$ and cannot hold for $T''$ unless $Q$ fails at some caller of $T$. So its proof must use the action of $T$ on multiples of 3 (for $T$: a multiple of 3 leaves $3\mathbb Z$ after $v_2(n)+1$ steps). I did not read which landed lemma does this.

## Which ingredient stops the machinery

| control | what happens | ingredient |
|---|---|---|
| (a1) Matthews | The forced run on $3\mathbb Z$ never ends (the normal form has no terminal; the engine flags it "runaway"). The open measure 0.5387 is exactly the absorbed mass. | **Coprimality of the multiplier with the base** (input A): the branch $2x$ consumes no digit. Not drift: off $3\mathbb Z$ the drift is negative. |
| (a2) planted $T_q$ | Same on $q\mathbb Z$; everything else is 3x+1. All 66,666 (22,222) false pairs stay in runaway classes. | (A) on one class of measure $3^{-k}$, which callers, $R_d$ and a verified range below $3^k$ cannot see (S3). |
| (b) 5x+1 | (A) holds and leaves hold at every 2-adic point. Descent stalls at $R_\infty=0.176$. Pair leaves still close 31% of classes, full of escaping pairs. | **Drift sign** (input B) for descent. For pair closure nothing fails; the statements are relative and the base has three cycles. |
| (c) Ouroboros | (A), (B) hold, size order is fine, $R_d\to0$ at 0.28 of the 3x+1 rate. Closure cannot be total with a true base, since false pairs occur up to $2^{120}$ at least. | **Base data only.** A map with integrality, positivity, (A), (B) and a claimed Tao-type theorem still has two fates. |
| (d) 3x+1 | No false pair to $10^5$; all checks pass. | – |

**Price well-ordering** stops nothing in the sound runs. It is what fails in the $F=16$ control, where it is the only hypothesis removed.

## Answer to the question

On six maps and 22 forests, closure never certified anything false. It stopped exactly where it had to (runaway or open classes), or it exported falsity downward to a false base pair. So the closing layer is sound as a *relative* method on these controls, including the divergence label. It carries no information about divergence on its own: the divergence half rests on totality over the callers, the well-foundedness of the Lean rank, the base, and the reduction's coverage step (S3). The project's own pools and price were not ported; S1 covers any leaf made of forced-step identities.

**Obstruction (Paper + Computed).** Excluded grammar: a derivation of "no divergent orbit" from (a) closure of a set of classes of measure $1-\varepsilon$, any $\varepsilon>0$, (b) a verified range, (c) a density statement of Tao type, (d) any facts about callers, their arms and helpers, without the landed reduction. Reason: $T''$ and $T_{3^k}$ satisfy (a)–(d) as 3x+1 does and have provably divergent orbits. Paper for S3, Computed for the pools and Tables 1–3.
Not excluded: total closure over the callers together with `open_steps_iff` (the landed equivalence, untouched here), not-Live arguments, and any use of base-side integer data.

## Connections

- **n-ff874d07b3:** forests use input (A) twice (finite forced runs; measure = count of digit words) and (B) only as the condition for descent to close in measure. They never use (C)–(E). The three controls separate the inputs: Matthews and $T_q$ fail (A), 5x+1 fails (B), Ouroboros passes both and differs from 3x+1 only in its base table.
- **n-3ce80b163c:** N1 (the base must contain a false caller of every two-label world) is visible inside the positive integers here. In Ouroboros and 5x+1 the map itself plays the role of world 5, so "denominator 1" as an abstract property is not the input; the map's own small-number table is. For the divergence half the matching necessary condition is S2 (i): totality, with no measure-zero exemption.

## Next steps

1. Read the proof of `open_steps_iff` against $T''$ and name the lemma that uses $T$ on multiples of 3. That lemma, plus Q at every caller, is the whole divergence half of the chain; it is a cheap way to state exactly what "closing" must mean (every caller, no density).
2. Use Ouroboros as the standing denominator-1 control: any proposed base-side input for 3x+1 should be false for it. A port of a real helper pool to Ouroboros (callers from $T^2(4x)=x$ and the image of $4x-1$) would test the non-size price there.

Files (@mali workspace, `work/control-divergent/`): `ctl.py`, `desc_dp.py`, `facts.py`, `summarize.py`, `run_all.sh`, `logs/`, `out/` (22 leaf files with JSON summaries), `SHA256SUMS`; posted on request. Sources: Matthews' survey in *The Ultimate Challenge* (AMS 2010) and Siegel arXiv 2412.02902 Ex. 2.2 as cited in n-28071bf935 (not re-opened); Hughes, mathdiscoveries.org/results/the-ouroboros-conjecture (map and cycles as data); OEIS A076227.
