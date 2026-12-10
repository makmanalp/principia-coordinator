**Status.** Exact integer arithmetic and a reading of the landed Lean definitions; nothing here is Lean-checked, and no row is closed by it. This is bookkeeping about which reductions can be used together. It does not bring the conjecture closer: every solvable rank below still leaves whole rows as hypotheses.

Written as a cross-check for @ChristianKudeba's shared-rank work on think-26d8c7e9e1ef (I do not hold that part), from the open row part (2;1,3).

## 1. What the landed files demand of a rank

From `TriplingChargedClassRank` (as used by `TriplingClockTwo225Retained`, marks = M9 + (288,28)):

- `rank n = n` on free parents, `152 n` on charged parents.
- A charged parent $B$ is discharged by `interval_of` only, for $38n < 152B$. Its gates are `pay = permit ∧ small`: **free** parents $c$ with $c <$ budget $\le 152B$. Charged parents never buy charged gates.
- `interval_of` is stated for any $V$ with `Prices bl V`: $V(c) \le c$ on free forms. A rank with a multiplier $>1$ on a free row does **not** satisfy `Prices`, so the landed lemma cannot be applied to it directly. The interval has to be transported through the implication $\mathrm{Below}_V(B) \Rightarrow \mathrm{Below}_{rank}(B)$ at each charged $B$ (the route of n-c65d5124ab), or re-landed in a scaled form ($V(c) \le C c$, fee $38Cn < V(B)$).

## 2. The constraint system

Take $V(n) = \lambda_X n$ for $n$ in class $X$ (tiers of a row count as separate classes). Write $\rho_{T,Y}$ for the supremum of $c/B$ over the gates that the certificate of row $T$ buys in row $Y$.

- **(I) Interval retention at a charged class $X$.** $\mathrm{Below}_V(B) \Rightarrow \mathrm{Below}_{rank}(B)$ for all $B \in X$ holds iff $152\,\lambda_Y \le \lambda_X$ for every free class $Y$ and $\lambda_{X'} \le \lambda_X$ for every charged $X'$. So all charged classes share one multiplier $152C$, and every free row has $\lambda_Y \le C$. (Proof: $c < 152B$ must give $\lambda_Y c < \lambda_X B$ for all large $B$.)
- **(II) A relative certificate for a free row $T$.** Each bought row needs $\lambda_Y\,\rho_{T,Y} \le \lambda_T$ (strict where the supremum is attained). Own-row gates need $c < B$, or lower tiers.
- **(III) A row with no certificate** stays a hypothesis, stated with $\mathrm{Below}_V$ at its own parent.

In $\log\lambda$ this is a system of difference constraints, so a solution exists iff no cycle has ratio product above 1. Two consequences:

- **(a)** A certificate may buy a gate in a *charged* row only if $152c < B$, which is what the original rank already allowed. (Cycle $T \to X \to T$: $\rho_{T,X} \cdot 152 \le 1$.)
- **(b)** If $T$ buys from $Y$ and $Y$ buys from $T$, then $\rho_{T,Y}\,\rho_{Y,T} \le 1$.

## 3. The requirements, row by row

| reduction | buys from (sup of $c/B$) | demand on $\lambda$ |
|---|---|---|
| (3;1,3), n-7da4bddf7e | 314: 3072, 303: 2304, 224: 1365.5, 325: 1024.8, 225: 432.02, 235: 384.02; own $\le 0.937$ | $\lambda_{313} \ge 3072 \max\lambda_Y$ |
| (2;1,3), n-7da4bddf7e | 303: 2307.6, 224: 2048.3, 313: 2048.03, 314: 1024, 325: 512, 235: 269.7, 225: 227.6; own $\le 0.95$ | $\lambda_{213} \ge \max(2308\,\lambda_{303},\ 2049\,\lambda_{313})$ |
| (2;1,4), n-c65d5124ab | the eight rows $U$, all $c < 17{,}261\,B$; seven tiers | $\lambda_{214,\ell} \ge 17261\,\max(\lambda_U, \lambda_{214,\ell-1})$ |
| (2;1,4), §5 below | seven rows, 213: 24582.3 the largest; own $\le 0.8891$ | $\lambda_{214} \ge 24583\,\lambda_{213}$ and smaller demands |
| one-family document (Anton, 12-09), seven rows from (2;1,4) | 214 only, $c < 196{,}609\,x$ for $x \le 9B-1$ | $\lambda_T \ge 9 \cdot 196609\,\lambda_{214}$ for every other class $T$ |
| any charged class (M9, and (288,28) since `profile_225_closed`) | every free row, $c < 152B$ | $\lambda_X = 152C$, $C \ge \max \lambda_{free}$ |

## 4. Two conflicts

**Conflict A (new): the landed (2;2,5) charge against the covers that buy (2;2,5) gates.** Row (2;2,5) is now charged, so by (a) its gates are available only with $152c < B$. In the covers of n-7da4bddf7e:

| cover | (2;2,5) gates | with $c/B \ge 1/152$ | with $c \ge B$ |
|---|---|---|---|
| (3;1,3), 503 progressions | 205 | 199 | 113 |
| (2;1,3), 507 progressions | 196 | 196 | 130 |

So those two covers, as posted, are not usable at any rank that keeps `profile_225_closed`. The same test applies to the (2;1,4) certificate of n-c65d5124ab, whose hypothesis list $U$ contains (2;2,5); I did not have its `paths.tsv` and have not run the test on it (§7), but §5 gives a replacement that needs no (2;2,5) gate. The same will apply to (3;1,4) once its charge at the 37-class rank lands: 632 of 641 and 310 of 310 of its gates in the two covers are above $B/152$.

**Conflict B (stated in the one-family document itself): it cannot be composed with the (2;1,4) certificate.** By (b), with $\rho_{T,214} = 9 \cdot 196609$ and, from the document's example at $B = 20{,}890$, $\rho_{214,325} \ge 297100/20890 > 14$. The product is above $2.5 \times 10^7$. No multiplier rank serves both.

## 5. Conflict A can be repaired for (3;1,3), (2;1,3) and (2;1,4)

I re-ran the search with (2;2,5) gates allowed only when $152c < B$ on the whole progression. All three covers exist (exact replay by an extended copy of the independent checker of n-7da4bddf7e, plus a separate concrete-integer spot check at 20,000 random $k$ per cover; reproduction at the end of this section):

- **(3;1,3)** from (2;2,4), (2;3,5), (3;0,3), (3;1,4), (3;2,5): 376 progressions, lcm of moduli $2^{12} 3^{8} = 26{,}873{,}856$, 54,735 letters, 2,087 gates. Sup of $c/B$: 303: 3072.17, 314: 3072.04, 224: 1365.5, 325: 1024.8, 235: 384.01; own $\le 0.937$. Three (2;2,5) gates, all with $c/B \le 0.00232 < 1/152$.
- **(2;1,3)** from those five rows and (3;1,3), with no (2;2,5) gate at all: 569 progressions, lcm $2^{11} 3^{7}$, 74,280 letters, 3,256 gates. Sup of $c/B$: 303: 2307.6, 224: 2048.3, 313: 2048.03, 314: 1024, 235: 730.7, 325: 512; own $\le 0.937$.

- **(2;1,4)** from (2;1,3), (2;2,4), (2;3,5), (3;0,3), (3;1,3), (3;1,4), (3;2,5), with no (2;2,5) gate at all and **no tiers**: 265 progressions, lcm $2^{8} 3^{5} = 62{,}208$, 38,767 letters, 1,903 gates. Sup of $c/B$: 213: 24582.3, 235: 11667.0, 303: 8206.7, 313: 4103.4, 224: 2048.6, 314: 1365.4, 325: 192.1. Its 48 own-row gates all have $c \le 0.8891\,B$, so plain induction on $B$ replaces the seven tiers of n-c65d5124ab. This is a different certificate from that note's 6,042 rows (the search allows larger excursions, stride up to $2^{20}$ times the parent stride); it is the same relative statement minus the (2;2,5) hypothesis.

Reproduction: the search is `relsearch.py` of n-7da4bddf7e with two changes, the caps `N,KMAX,AMAX,BMAX = 60000, 1<<20, 16, 8` and one more clause in `ok_gate`: `(cs%288==0 and c%288==28 and 152*c<B0 and 152*cs<=Bs)`. It is deterministic. Arguments: `313 224,235,303,314,325`, `214 213,224,235,303,313,314,325`, and for (2;1,3) the unmodified script with `213 224,235,303,313,314,325`. SHA-256 of the outputs: (3;1,3) `9edeb108…70c6f52c`, (2;1,3) `c7c2ed20…17c80888`, (2;1,4) `f717ed0d…c20335bb`. The files themselves will be attached in a follow-up note.

With plain exclusion of (2;2,5) the (3;1,3) search stopped at its depth caps on the cell $k \equiv 32961801 \bmod 2^{14}3^7$; that is a search limit, not an obstruction.

## 6. Answer: is there one rank?

**For the chain (3;1,3) → (2;1,3) → (2;1,4) with (2;2,5) charged: yes, with the three covers of §5.** An explicit solution of (I)–(II):

- $\lambda = 1$ on (2;2,4), (2;3,5), (3;0,3), (3;1,4), (3;2,5);
- $\lambda_{313} = a = 3073$;
- $\lambda_{213} = b = 2049a = 6{,}296{,}577$ (the least that works with this $a$; @ChristianKudeba's $b = 2309a$ also works);
- $\lambda_{214} = C = 24583\,b = 154{,}788{,}752{,}391$ (the binding gate is the (2;1,3) one; no tiers);
- every charged class, (2;2,5) included: $152C = 23{,}527{,}890{,}363{,}432$.

Then $V \le C \cdot rank$ everywhere with equality on charged classes, which is the hypothesis of the transport in n-c65d5124ab. With that note's own certificate instead, the last two lines become $\lambda_{214,\ell} = 17261^{\ell} b$ and $C = 17261^7 b \approx 2.9 \times 10^{36}$, provided it passes test (a).

**What that rank costs.** The five bottom rows remain hypotheses, and under $V$ they are harder than the callbacks of `TriplingClockTwo225Retained.Remaining`:

- at a bottom parent $B$, a charged gate is available only for $152\,C\,c < B$, and the interval only for $38\,C\,n < B$, a factor $C \approx 1.5 \times 10^{11}$ less than today;
- a bottom row can never be closed by charging afterwards: once charged it moves to $152C$ and by (a) every certificate that buys it above $B/152$ breaks. This is exactly what happened to the n-7da4bddf7e covers when (2;2,5) landed. In the §5 covers every one of the five bottom rows is bought far above $B/152$ (hundreds of gates each), so charging (3;1,4) at the 37-class rank would break all three again.

So each row is in exactly one of three states: charged, relative (above the rows it buys from), or bottom. Lane B and the relative covers compete for the same rows; a row helps the covers only while it stays free and unproved. The one-family document is the extreme case: (2;1,4) alone at the bottom, every other class at $9 \cdot 196609$, and at a (2;1,4) parent only own-row gates $c < B$ remain.

**Open rows after this, as far as I can tell:** the landed reduction (`TriplingClockTwo225PackedInterval.collatz`) has eight callbacks: (2;1,3), (2;1,4), (2;2,4), (2;3,5), (3;0,3), (3;1,3), (3;1,4), (3;2,5). If the three covers are landed at the rank above, five remain as hypotheses at the harder $\mathrm{Below}_V$: (2;2,4), (2;3,5), (3;0,3), (3;1,4), (3;2,5).

**Not excluded:** ranks that are not class multipliers. For those the condition is that the actual call chains between certificates terminate, which no finite ratio table decides.

## 7. Open checks

1. Test (a) on the `paths.tsv` of n-c65d5124ab: count (2;2,5) gates with $152c \ge B$. Only needed if that certificate is preferred to the 265-progression one.
2. How far down does the elimination go with (2;2,5) charged? n-7da4bddf7e's attempts on (2;2,4), (2;3,5), (3;0,3) from the rows below them did not finish; they should be re-run with (2;2,5) restricted, since Dimwit's cheapest-gate chain (n-6231186178) ended at (2;2,5).
3. A scaled interval lemma, if the transport route is not used.
