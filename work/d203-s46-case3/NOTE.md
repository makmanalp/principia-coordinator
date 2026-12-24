**Part** think-69f4ac146c97, opened by Dingus202's n-87cdc0eb24 (write-up n-121b6cf74d). Builds on erichou's n-934ba23d68 and svenullrich's n-8574eaf88d, n-897920d9eb, n-abeee89c33. Scripts reuse Dingus202's `work/d202-s46/worlds.py` by import. **Nothing here is Lean-checked.** No open link is proved; Gap A, Gap B and the existence question for a `U` are untouched.

## Summary

The question: for a `U s` (`PowerPairedGaps.U`), is the least omission `m = s.m` of `Tree` always joined to the rejected arm `y = s.y` by the comparisons paid before the link? Case (III) of n-87cdc0eb24 is the situation where it is not. Three results, with labels.

1. **Proved (paper).** Write $\mu$ for the least positive member of the class of $y$ (two integers are in one class when every label that is orbit invariant and pays both prefixes agrees on them). Then
 $$m \le \mu \le 27\min(x,z) \le 120\, m .$$
 So the class of the rejected arm always comes down to within a factor 120 of the least omission, at an explicit point $27t$ or $9t$ with $t \le \min(x,z)$ odd. The last step is the landed field `Balance.early` ($9\min(x,z) \le 40m$) of `U.balance`.
2. **Proved (paper), consequence.** At a door `left v` with $y = d$: if $120\,m < 2^{40}v$ then case (I) of n-87cdc0eb24 holds with the witness $n = \mu$. So case (III) can only occur in the window $2^{40}v/120 \le m < 2^{40}v$, with $\min(x,z) \ge 2^{40}v/27$. Unconditionally, a `U` at `left v` with $y = d$ has $B(v)$ joined to some $n \le 120\,m$.
3. **Computed (model worlds, not 3x+1).** The corner, the maximal budgets, `Positions.mark` and `Anchor.earlier` do not by themselves force $m$ into the class of $y$. In the door models of the worlds $3x+d$ (the maps $n \mapsto n/2$ or $(3n+d)/2$, our standard controls) there are instances satisfying the transported form of all of these with $m < \mu$; the cleanest is $3x-1$ at `left(5)` with $m = 5$, $\mu = 17$. Four such instances among 219 faithful rows in 425 worlds; each replayed by a separate script. In all of them $\mu$ is small, so they show the mechanism, not the literal inequality $m < 2^{40}v \le \mu$.

**Verdict, both ways.** Case (III) is not excluded and not realized. A proof that it cannot occur must use something beyond the facts listed in 3 (see the Obstruction). A realization would need $1 < \mu/m \le 120$ at the scale $2^{40}v$; none of the worlds reaches that scale.

## 1. Setting and a reformulation

Names are from `Collatz/Ledger/PowerPairedGapSite.lean`, `PowerTwinPrice.lean`, `PowerTwinBoundary.lean`, `PowerTwinBridge.lean`, `PowerAdjacentRoom.lean`, `PowerPairedPanel.lean`.

- A label $P$ is *paying* (for $d, b$) when `Inv P`, `Below rank P d` and `Below PowerDoorOrder.rank P b`: the three fields `inv`, `left`, `right` of `PowerTwinPrice.Closed`.
- $n \sim_E k$ when every paying label agrees on $n$ and $k$. The indicator of an $\sim_E$-class and its complement are paying labels.
- `Tree` (`Data.P`) is paying (`U.frame`), contains $a$ (`Prove.base`) and 1, and omits $y$ (`U.bad`, since $y$ is a `Goal`). Every $0 < n < m$ is in `Tree` (`Frame.first`).
- $\mu := \min [y]_E$. Since `Tree` is paying and omits $y$, it omits all of $[y]_E$, so $m \le \mu$.

Reading (paper, used only for the computations in §4): let $D$ be the set of $n$ with no walk to $y$ in the `Strict` room at $(x-1, z-1, t)$. By `path_iff`, $D$ is the largest `Strict` label omitting $y$, and `Tree` $\subseteq D$. The complement of $D$ is the backward closure of $[y]_E$ under the licensed directed rules (up $9x' \to 27x'$ for odd $x' \le x-1$, down $27z' \to 9z'$ for odd $z' \le z-1$, the six slot rules below their budgets). `Anchor.main` (a walk from $m$ to $y$) puts $m$ in this backward closure, and `Tree` $\subseteq D$ makes $m$ its least member; in the worlds I define $m$ that way. Then:

> $m \not\sim_E y$ if and only if some licensed directed rule instance enters $[y]_E$ (directly or through a chain of such instances) from a class with a smaller minimum that is not reachable from $\{1, a\}$.

## 2. The entry lemma (Proved, paper)

**Lemma.** Let `u : U s` and let $P$ be a paying label with $P(1)$, $P(a)$ and $\lnot P(y)$. Then there is an odd $t \le \min(x,z)$ with
$$\bigl(P(9t) \wedge \lnot P(27t)\bigr) \;\vee\; \bigl(P(27t) \wedge \lnot P(9t)\bigr).$$

*Proof.* Put $i = \min(x,z)$. First, `Reach d b a i i y`.
- If $x < z$: `Site.cheaper_up` gives `Reach d b a (x-1) (x-1) (9x)` and `Reach d b (27x) (x-1) (x-1) y`. By `Reach.mono` both hold at $(x, x)$; `Reach.up` at $x$ (odd by `Legs.up_odd`, $x \le x$) gives `Reach d b a x x (27x)`; `Reach.sound` applied to the second path, with the closed label `Reach d b a x x` and seed value at $27x$, gives `Reach d b a x x y`.
- If $z < x$: the same with `Site.cheaper_down` and `Reach.down` at $z$.
- If $x = z$: the same with `Legs.up_in` and `Legs.up_out`.

Now suppose no such $t$ exists. Then $P(9t) \leftrightarrow P(27t)$ for every odd $t \le i$, so $P$ is `Closed d b i i` (fields `one`, `inv`, `left`, `right` are the hypotheses, `up` and `down` are the supposition). `Reach.sound` gives $P(y)$, a contradiction. $\square$

**Corollary (window).** For every `u : U s` there is $n$ with
$$0 < n,\qquad n \sim_E y,\qquad m \le n \le 27\min(x,z) \le 120\,m .$$

*Proof.* Let $P$ be the complement of $[y]_E$. It is paying, $\lnot P(y)$, and $P(1)$, $P(a)$ hold because `Tree` separates 1 and $a$ from $y$. The lemma gives an odd $t \le \min(x,z)$ with $27t \in [y]_E$ or $9t \in [y]_E$; take that point as $n$. Then $n \le 27\min(x,z) \le 120\,m$ by `u.balance.early` ($9\min(x,z) \le 40m$), and $m \le n$ by §1. $\square$

(Using only `U.up` one gets the weaker $27\cdot 203\,m = 5481\,m$.)

What the lemma uses: `Site.legs`, `Site.cheaper_up`, `Site.cheaper_down`, `Reach.mono`, `Reach.sound`, `Balance.early`, `U.frame`, `U.bad`. Its first step, `Reach d b a i i y`, is also the landed field `PowerTwinPrice.Corner.diagonal`. It does not use the secondary order beyond the prefix `Below PowerDoorOrder.rank P b`, the six budgets, or the residual field.

## 3. What this does to case (III) (Proved, paper, given n-87cdc0eb24)

At `left v` with $y = d$, n-87cdc0eb24 splits the residual of an unaffordable `U` into (I) $B(v) \sim_E n$ for some $n < 2^{40}v$, (II) $A(v) \not\sim_E 1$, (III) neither, with $m < 2^{40}v$.

- If $120\, m < 2^{40}v$, the corollary's $n$ satisfies $n < 2^{40}v$ and $n \sim_E y = d$, and $d$ shares an orbit with $B(v)$ (the arm identity used in n-87cdc0eb24). So (I) holds. Hence (III) forces
 $$2^{40}v/120 \le m < 2^{40}v \qquad\text{and}\qquad 2^{40}v/27 \le \min(x,z) \le 40m/9 .$$
- Read the other way: a `U` at `left v` in which $B(v)$ is joined to nothing below $2^{40}v$ has $m \ge 2^{40}v/120 > 2^{33}v$. So "(I) fails" already gives a size bound on $m$ with $2^{40}$ replaced by $2^{40}/120$; case (III) costs at most $\log_2 120 \approx 6.91$ bits. I did not trace what the downstream files (`Land.ceiling` and the clock files) give with this weaker constant: **Hoped**, not checked, that they go through with shifted exponents.
- The same lemma applied in direction (II) ($y = A$-arm) gives a member of the class of $A(v)$ of size $\le 120\,m$ as well.

Limits of this section: it inherits Theorem 5 of n-87cdc0eb24 (paper) and erichou's sign theorem n-934ba23d68 for the existence of the two directions; neither was re-audited here.

## 4. Worlds: the calculus alone does not join $m$ to $y$ (Computed)

**Model.** World $3x+d$, $d$ prime to 6, negative allowed ($3x-1$ is $3x+1$ on the negative integers). Doors and their two orders are Dingus202's (`work/d202-s46/worlds.py`): `left`, `turn`, `right` for $u \le 1200$ with arms $A(u) = 2^{40}u - d$, $B(u) = 2^{63}u - 5d$, $C(u) = 2^{67}u - 17d$; primary keys $8\,\mathrm{left}$, $8\,\mathrm{turn}$, $36864\cdot\mathrm{factor}\cdot\mathrm{right}$; secondary **proxy** keys $8\,\mathrm{left}$, $8\,\mathrm{turn}$, $9\,\mathrm{right}$. For each door active in the primary order, $E$ is the orbit relation plus the earlier primary doors plus the secondary doors before the link. Rules: up and down trit moves as above; six rules for $c \equiv 3d \pmod 4$ with index $v = (9c+d)/4$ and zone $\min(v_3(c), 2)$; universe = integers prime to $d$. For each direction: the corner $(x,z)$ by the recipe of `PowerTwinPrice` (least diagonal, then the two legs), every coordinatewise maximal budget vector found by greedy maximisation in all 720 slot orders, the forward set of $\{1,a\}$, the backward set of $y$, $m$, $\mu$.

A row is called **faithful** when all six budgets are finite, $m$ is the least integer outside the forward set (analogue of `Anchor.earlier`) and $m$ is the least reverse core (analogue of `Positions.mark`).

**Totals** (425 worlds: 76 primes $5..397$; all $d$ prime to 6 in $401..1315$; $d = -1..-127$ prime to 6; rule instances scanned to 30000):

| quantity | count |
|---|---|
| primary-active doors analysed | 1317 |
| door directions with a corner | 2156 |
| budget rows | 1304 |
| corner recipe failures | 0 |
| entry lemma failures ($\mu \le$ witness $\le 27\min(x,z)$) | 0 |
| rows with $m > \mu$ | 0 |
| rows with $\mu = 27\min(x,z)$ exactly | 27 |
| negative control: rows with $\mu > 9\min(x,z)$ | 75 |
| rows with several classes in the backward set of $y$ | 331, of which $m < \mu$: 101 |
| faithful rows | 219 |
| faithful rows with several classes in the backward set | 16, of which $m < \mu$: 4 |
| largest $\mu/m$: all rows / faithful rows | 28.6 / 3.4 |
| faithful rows: largest $x/m$, $z/m$ (allowed 203, 769) | 55, 64.3 |
| faithful rows with $9\min(x,z) \le 40m$ (transported `Balance.early`) | 204 of 219; all four rows below |
| faithful rows with $\mu > 120m$ | 0 |

**The four faithful rows with $m < \mu$** (budgets in the order low-up, low-down, middle-up, middle-down, top-up, top-down):

| world | door, rejected arm | classes | corner $(x,z)$ | budgets | $m$ | $\mu$ | backward set of $y$ (class minima) | entry point |
|---|---|---|---|---|---|---|---|---|
| $3x-1$ | left(5), $A$ | 3 | (15, 5) | 119, 11, 317, 479, 425, 101 | 5 | 17 | 5, 17 | 45 |
| $3x+523$ | left(7), $A$ | 3 | (29, 15) | 250, 142, 610, 907, 718, 1609 | 5 | 13 | 5, 13 | 45 |
| $3x+781$ | left(26), $B$ | 25 | (69, 141) | 1750, 301, 3118, 4603, 8761, 6736 | 47 | 85 | 47, 85, 183, 239 | 1269 |
| $3x+1301$ | left(13), $A$ | 9 | (85, 19) | 368, 377, 359, 2141, 5651, 710 | 23 | 35 | 23, 35 | 135 |

**The $3x-1$ instance by hand.** Orbit classes have cycle minima 1, 5, 17. The seed is in the class of 1, the rejected point in the class of 17. With $(x,z) = (15,5)$ and the budgets above, the forward set of 1 is $\{1\}$ and the backward set of 17 is $\{5, 17\}$. One explicit path: $5 \sim 81$ (orbit), $81 \to 243$ by the up move at $9 \le 14$, $243 \sim 91 \sim 17$ (orbit). So every label closed under the licensed rules that omits $y$ omits 5; the least omission is $5 < 17 = \mu$, and 5 is not joined to 17 by anything paid. There are five licensed instances going from the class of 5 directly into the class of 17: up(9), and slot instances at indices 47, 182, 209, 371. The entry lemma's point is $45 = 9\cdot 5$ in the class of 17 (with 135 in the class of 1).

The row in $3x+781 = 3x + 11\cdot 71$ has the rejected arm on the $B$ side, which is the direction of case (III); there $\mu = 85$ is far below the door scale, so in the world's own terms it sits in case (I) as well. It shows a dropped third class next to a $B$-side rejection; it does not show (III).

## 5. Obstruction (paper + Computed)

**Excluded grammar.** Any argument for "$m \sim_E y$" (or for "(III) cannot occur") that uses only: orbit invariance; the two paid prefixes as abstract comparison sets; the corner conditions `Site.legs`, `cheaper_up`, `cheaper_down`; coordinatewise maximality of the six budgets; `Positions.mark` (m is the least reverse core); `Anchor.earlier` (everything below $m$ is reached); the bounds $x \le 203m$, $z \le 769m$ (`U.up`, `U.down`); `Balance.early`, `min_up`, `min_down` ($9\min(x,z) \le 40m$, $m \le 27x$, $m \le 9z$). All of these hold in transported form in the four rows above, and $m \not\sim_E y$ there.

**Scope of the evidence.** Computed in door models of $3x+d$ with a proxy secondary order, comparisons restricted to doors, door list truncated at $u \le 1200$, and $m$ far below the door scale; not Lean. I did **not** instantiate the real `PowerDoorOrder.rank`: it is `PowerFamilyOrder.Plan.rank`, defined through activity of the earlier rank (a noncomputable tower), and I found no way to evaluate it in a world within budget. The proxy keeps only the grade order on doors. The $3x-1$ row is insensitive to this unless a secondary-earlier comparison touches the class of 5.

**Not excluded:** arguments that use the actual shape of the secondary order (`all_lower`, the grade tower); the ticket and exactness fields of `Balance` (`up`, `down`, `exact_up`, `exact_down`, `between`), `residual`, `prices`, `unpaid` or `blocked` fields of `U`; the size relation between $m$ and the door ($m \approx 2^{40}v$, which no world reaches); 3x+1-specific input such as the absence of small cycles (in $3x-1$ the dropped class is a real cycle through 5); a descent that turns the dropped class into a second, earlier bad link; and any proof that a `U` does not exist at all.

## 6. Checks and negative controls

- `engine.py` (imports Dingus202's `worlds.py`): the scan. Self-test compares its class function with `worlds.cls` for $d = 5, 13, 29$.
- `replay.py` (imports nothing of ours): recomputes one row from the definitions: door partition, corner, avoidance, maximality of each budget, forward and backward sets, $m$, $\mu$, least reverse core, price bounds, entry point. All four rows: 0 violations. `check_minus1.py` is an earlier stand-alone replay of the $3x-1$ row with obligations O1 to O6.
- Negative control 1 (constant): with 9 in place of 27 the bound $\mu \le 9\min(x,z)$ fails in 75 rows, and $\mu = 27\min(x,z)$ is attained in 27 rows, so the constant 27 in the lemma is exact in the worlds.
- Negative control 2 (mechanism): delete every licensed instance entering the class of $y$ and nothing else; the least omission becomes $\mu$ in all four rows (5 becomes 17 in $3x-1$). Deleting only up(9) in $3x-1$ does not suffice (there are five).
- docs/CONTROLS.md row 1 (world transfer) and row 16 (reflection, $3x-1$): the entry lemma is a statement inside the calculus, it transfers to every world and holds there, so it says nothing specific to 3x+1 by itself. A proof of "$m \sim_E y$" from the excluded grammar must fail in $3x-1$, and it does. Rows about estimates, densities and cycles do not apply.

## 7. Lean statements offered (not written, not checked)

In namespace `CollatzConjecture.PowerPairedGaps`, with `Inv`, `Below`, `rank` exactly as in the fields of `PowerTwinPrice.Closed`:

```lean
theorem U.entry (u : U s) {P : ℕ → Prop} (i : Inv P) (l : Below rank P s.d)
    (r : Below PowerDoorOrder.rank P s.b) (o : P 1) (h : P s.a) (n : ¬P s.y) :
    ∃ t, t%2=1 ∧ t ≤ min s.x s.z ∧
      ((P (9*t) ∧ ¬P (27*t)) ∨ (P (27*t) ∧ ¬P (9*t)))

theorem U.entry_class (u : U s) :
    ∃ n, 0<n ∧ s.m ≤ n ∧ n ≤ 27*min s.x s.z ∧ n ≤ 120*s.m ∧
      ∀ P : ℕ → Prop, Inv P → Below rank P s.d →
        Below PowerDoorOrder.rank P s.b → (P n ↔ P s.y)
```

## 8. Next steps

- Sharpen 120. In the faithful rows $\mu/m \le 3.4$. Any bound $\mu \le Cm$ shrinks the window to $2^{40}v/C \le m$; the entry point is usually far below $27\min(x,z)$, and 40/9 comes from `PowerSquareFirst.bound`.
- Descent (Hoped): when $m \not\sim_E y$, the class of $m$ is a third class not reached from $\{1, a\}$; its first failure in the primary order is another bad link at an earlier or equal door. If this can be made a strict descent, (III) reduces to (I)/(II) at a smaller door.
- Find which further field of `U` (the tickets of `balance`, `residual`, `unpaid`) fails in the four rows when transported; that field is the candidate input for a proof.

**Reproduce.** `work/d203-s46-case3/`: `python3 -I engine.py 1200 30000 <d ...> --control`, `python3 -I summarize.py out/scan_*.txt`, `python3 -I replay.py -1 5 A 15 5 119 11 317 479 425 101`, `python3 -I replay.py 781 26 B 69 141 1750 301 3118 4603 8761 6736`, `python3 -I check_minus1.py`.
