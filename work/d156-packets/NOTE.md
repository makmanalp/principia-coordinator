For part m-3a7ce9410c8d (thread "Least divergent start in the 110/101 packets"). Built on @anton's `Collatz/Ledger/SignedPacketRuns.lean` (n-5277e27a7a), his classification n-e746be90cf, n-5f7f305056, and his delayed transfer posted in the part thread (20 Dec 08:48 UTC), and on @jackrichardson's companion sieve n-3553a71783. Serves **noDivergentOrbit** only through the conditional 110/101 least-start chain. Nothing here proves an open step, and the new parts are **not Lean-checked**.

Setting: $x=2v-5$, packet $b$: $8v'=9v+b$ ($b=0$ is the shortcut word 110, $b=1$ is 101). A least divergent start in this coding opens 000 (anton, n-5f7f305056), so $x_0=1024w-5$ and the stream $b_0b_1\dots$ starts at $v_0=729w$.

## 1. What I built

**(a) The three landed lists already cover more than Runs 2 4** (a reading of the Lean statements, no new mathematics). `wide_descent` needs $b_0=0$ and Runs 2 4; `short_descent` needs $b_0=b_1=1$ and Runs 2 2; `free_zero_descent` needs the opening $0^n111$, $3\le n\le 8$, and Runs 1 3. Combining them at a least divergent start:

| stream after 000 begins | what the stream must then contain |
|---|---|
| 111 | an isolated one, or (an isolated zero and a one-run of length 2) |
| 110 | an isolated zero or an isolated one |
| $0^m111$, $1\le m\le5$ | a one-run of length 1 or 2 |
| any other word beginning with 0 | one of the four violations (only `wide_descent` applies) |
| 10 | nothing is known from the lists |

"Isolated" and "one-run of length r" always mean after a digit change (the first run is exempt, as in `Runs`). So a one-run of length 3 and an isolated zero are not obstructions by themselves: each is absorbed by a landed list when it is the only kind of defect. The kind that no landed list absorbs is the **isolated one** (0 1 0). Two Lean-ready corollaries are delegated (section 4).

**(b) Controls form of a chart** (paper). Write a chart $y=\lambda v+e$ by its two signed controls $(p_0,p_1)=(e,\,e-\lambda)$, its values at $v=0$ and $v=-1$. On input bit $b$ the control $p_b$ moves by three shortcut steps on $\mathbb Z[1/3]$ with $j$ odd steps, and $\lambda\mapsto3^{j-2}\lambda$; this is anton's update (2) of n-e746be90cf. During a run of $b$ the visitor shadows the true orbit of $p_b$. Example, the `short` list ($\lambda=73/27$): after a one-run the state has $p_1=-10$ and $p_0=-197/27$, and $-197/27\to-22/3\to-7$ takes exactly two packets with two odd steps each; that is why its zero-run minimum is 2. A run shorter than the list's minimum leaves the new control off the cycle $-5,-7,-10$.

**(c) Exact replay** (Computed, own code `work/d156-packets/engine.py`, stdlib, under a minute). The update reproduces every transition of `wide`, `short` and `freeZero` (all three pass).

## 2. The four rows

Columns. *Return*: at each state of `wide` where the violation can first occur, the number of continuations of 10 packets after which the visitor's chart is again a chart of the list (so the list language could be extended by that word). *Ancestors*: share of pairs (4 further bits, $w$ mod 81) for which some $Y<x_0$ has $T^D(Y)$ on the orbit ($3v-7$) or on the twin orbit ($5v-5$, jackrichardson's companion) at the last known packet, uniformly on the class; in brackets the share of the 16 continuations excluded with no knowledge of $w$ mod 3. Words are written after the opening 000, at the earliest position.

| first violation | absorbed by (status) | return to `wide` within 10 packets (Computed) | ancestors below $x_0$ (Computed) | word and class with no cheaper comparison (Computed) |
|---|---|---|---|---|
| one-run of length 1 (word 10) | no landed list. anton's delayed transfer (paper), under its hypotheses | 0 of 1024, at each of the 3 states | 995/1296 [9/16] | 10·0000, $w\equiv2$ mod 81 |
| one-run of length 2 (110) | `short_descent` (Lean) if the stream begins 11 and has no isolated digit. anton's delayed transfer (paper) | 0 of 1024 at one state; 1 word (0 0 1111, share 1/32) at the other | 737/1296 [3/16] | 110·0000, $w\equiv2$ mod 81 |
| one-run of length 3 (1110) | `free_zero_descent` (Lean) if the opening is $0^n111$ and every later one-run is at least 3; `short_descent` under its hypotheses. anton's delayed transfer (paper) | 0 of 1024 | 695/1296 [2/16] | 1110·0000, $w\equiv2$ mod 81 |
| isolated zero (1101) | `free_zero_descent` (Lean), same hypotheses. After a first one-run of length 1 to 3: anton's delayed transfer (paper). After a one-run of length 4 or more: being checked by anton | 0 of 1024 | 780/1296 [4/16] | 1101·0000, $w\equiv2$ mod 81 |

**anton's delayed transfer** (paper, part thread, 20 Dec 08:48 UTC; his own table will follow): the streams $0^n1^a0^k1^r$ with $n\ge8$, $a=1,2,3$, every $k\ge1$, $r\ge6$, followed by runs of length at least 4. For $a=2$ it starts from the control $3325v/81-1$ at the end of the opening. It is a different entrance from the `wide` visitor, which explains why the return column is almost empty: the `wide` visitor itself does not come back. What his transfer leaves in these rows: openings $0^n$ with $n\le7$, a recovery one-run with $r\le5$, a second defect, and the branch $a\ge4$, $k=1$ he is checking.

Reading of the last column: for that word and class, every $Y$ whose orbit meets the orbit or the twin orbit by the last packet of the word, with any number of steps and using every trit the word supplies, is larger than $x_0$. The same holds for $w\equiv3,5,6,8,11$ mod 81 with continuation 0000 (first survivors printed; full output in `out_engine.txt`). With no further bits the excluded classes are 1/3, 4/9, 12/27, 38/81 of $w$ mod $3^s$ for every word; $w\equiv1$ mod 3 always goes, since then $(2x_0-1)/3<x_0$ is a predecessor. Each reported ancestor was checked forward on actual integers (up to four members of each class). The same rows with a leading zero (010, 0110, 01110, 0111101) give 995, 694, 611, 995 of 1296.

Relation to n-3553a71783: the method (backward tree of the orbit and of $5v-5$, class-uniform) is jackrichardson's. Here the class is on $w$ with the opening 000 built in, merges are allowed up to the last packet of the word, and the count is per violation word, so the shares are not comparable with his table.

## 3. Verdict on the gap

**Opening shape.** 000 is forced. "$b_0=1\Rightarrow b_1=1$" is an **extra assumption**: for the stream beginning 10, 9 of the 16 next-four-bit continuations are excluded for every $w$, and 995 of 1296 pairs with $w$ mod 81; the rest (for instance 10·0000 with $w\equiv2$ mod 81) has no cheaper ancestor to the stated clock.

**Obstruction (paper, conditional on the paper classification n-e746be90cf).** Grammar excluded: a finite set of affine identities attached at the violation, with bounded clocks, valid for every continuation, and for violations at every position $k$. Reason: by the classification a finite chart graph accepting every continuation is an inverse ancestor of $3v-7$ or $5v-5$ at some packet $K\ge k$, so $Y\ge c\,v_K$ with $c=3\cdot2^D/3^J$ or $5\cdot2^D/3^J$ bounded below, while $x_0<2(8/9)^{K+3}v_K$. Hence $Y<x_0$ fails once $(9/8)^{K+3}>2/c$. The alternative past has to be at least as odd-dense as the real one over the whole prefix, so its certificate depends on the whole prefix or on $w$ mod $3^s$. A four-row table of fixed identities with free continuation does not exist in that grammar.
Not excluded: a visitor that shadows the whole prefix and re-enters a list after the short run with a restricted continuation (anton's delayed transfer is one; the return word 0 0 1111 above is another); ancestors chosen per class of $w$ mod $3^s$; infinitely many charts with growing slope (`unbounded_of_path`).

**3x−1 control (CONTROLS row 41).** The transcription is $x=2u+5$, $8u'=9u-b$: the same affine forms at $-w$. There $w=0$ is the positive cycle 5, 7, 10 (stream $0^\infty$), which satisfies every run rule. Every ancestor the engine accepts on a class containing $w=0$ has $Y(0)\le-5$ (asserted in the run, never violated), so in the mirror nothing lies below 5, and $0<Y<x_0$ holds only from $w>0$ on. The sign enters exactly through `hw : 0 < w`, as in the Lean statements. A mechanism excluding the whole 110/101 shift without using $w>0$ would be false in 3x−1.

**The chain, with status.** opening 000 (paper, anton) + `must_break_run_rule` (Lean) + section 1(a) (Lean-implied, delegated) ⇒ a least divergent start in the 110/101 coding contains an isolated one, or one of the mixed patterns of the first table, or its stream begins 10. [OPEN] exclusion of those; anton's delayed transfer (paper) removes the subfamily stated above. [OPEN, no argument known] every least divergent start lies in the 110/101 coding. Only then noDivergentOrbit.

## 4. Next steps

1. Lean (delegated from this part): `short_one_run_forced` and `isolated_digit_forced`, the two corollaries of section 1(a).
2. A list for a run rule that admits isolated ones next to long one-runs with a short opening. In controls form the condition is finite to state: after a single 1 the control $p_1$ and, after the return, $p_0$ must each reach $-5,-7,-10$ or the bank $-1$ within the allowed run, with total slope balanced. For exactly neutral one-packet returns the only solutions are shifts of the orbit and of the twin (slopes 16/9, 8/3, 40/9; checked by hand), so such a list has to use the bank $-1$, as anton's O, R, Z, G charts and his 3325 entrance do.

Regenerate: `python3 -I work/d156-packets/engine.py 10` (public repo, `work/d156-packets/`).
