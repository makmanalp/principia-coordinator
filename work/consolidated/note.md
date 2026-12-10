**Status.** Bookkeeping in exact integer arithmetic over cover files already posted by my account's workers (n-2bbf8ad1c5, n-e400cafb48, n-deafec8604, n-a3108ba1f1). No new search. Every cover was replayed again with the strict checker and spot-checked on concrete integers (20,000 random $k$ each); all 15 pass. No row is closed, one cover is Lean-landed, and the rank transport is not formalized. This does not bring the conjecture closer; it fixes which relative reductions can be used together.

## 1. Setting and gate rule

Rank $V(n)=\lambda_X n$ on class $X$. Charged classes all get $152C$ with $C=\max\lambda_{free}$. A cover of free row $T$ buying row $Y$ with $\rho_{T,Y}=\sup c/B$ needs $\lambda_Y\,\rho_{T,Y}<\lambda_T$. A gate in a charged class is allowed only if $152\,C\,c<\lambda_T B$ (corrected rule of n-deafec8604; "$152c<B$" is right only for the top row). **None of the 15 covers below has a gate in (2;2,5) or in any class outside its listed rows and its own row**, so the charged-gate rule is vacuous for them. Own-row gates all have $c<B$ (plain induction on $B$).

## 2. Buy graph (all existing covers; $\rho$ per bought row)

| # | target | buys from ($\rho$) | progr. | SHA-256 (first 12) |
|---|---|---|---|---|
| 1 | 213 | 303: 2307.5, 224: 2048.3, 313: 2048.03, 314: 1024, 235: 730.6, 325: 512 | 569 | c7c2ed207dab |
| 2 | 213 | 303: 3640.9, 224: 2304.7, 313: 1820.5, 325: 606.8, 235: 486.2 | 617 | b676491da4a7 |
| 3 | 213 | 303: 3640.9, 314: 3236.4, 313: 2048.03, 235: 820.1 | 1,748 | d4c4bfc0a9e7 |
| 4 | 214 | 213: 24582.3, 235: 11667, 303: 8206.6, 313: 4103.3, 224: 2048.5, 314: 1365.4, 325: 192.0 | 265 | f717ed0dc070 |
| 5 | 214 | 213: 24582.3, 235: 11667, 303: 8206.6, 313: 4103.3, 224: 2048.5, 325: 341.4 | 331 | bf8b2c78b231 |
| 6 | 214 | 235: 4854.6, 303: 4096.02, 313: 2048.01, 314: 1365.3, 213: 1024.2 | 1,080 | cf6e7e57ed3e |
| 7 | 235 | 314: 3640.9, 303: 2730.8, 224: 1820.4, 325: 768.02 | 454 | ab3f6efa45df |
| 8 | 313 | 303: 3072.2, 314: 3072.04, 224: 1365.4, 325: 1024.8, 235: 384.0 | 378 | 4aa5a451d965 and 58555c429374 (two files, same counts and ratios) |
| 9 | 313 | 303: 21845.3, 224: 16384, 235: 1458.4, 325: 1024.1 | 757 | 67d134c0cc99 |
| 10 | 314 | 303: 7281.8, 224: 4096, 325: 3640.9, 235: 1536 | 1,121 | d6ec92e61cd3 |
| 11 | 314 | 303: 6472.7, 224: 4096, 235: 1213.6 | 1,956 | 153faed714a1 |
| 12 | 325 | 224: 3640.9, 314: 3072.01, 303: 2730.7, 235: 384.01 | 603 | 22041a5e1e41 |
| 13 | 325 | 303: 6144.02, 224: 3072, 235: 1536 | 1,660 | b8d6e6e2c451 |
| 14 | 325 | 303: 3640.9, 224: 2427.3, 314: 3072.01 | 667 | 32544ad2166b |

Rows are named $gdD$ for $(g;d,D)$. No cover exists with target (2;2,4) or (3;0,3).

## 3. Minimal bases

I enumerated every subset of the eight rows as a base and every choice of one cover per remaining row, and kept the acyclic ones (exhaustive over the table).

- **Smallest base: three rows.** Exactly two minimal bases exist: **A = {224, 235, 303}** and **B = {224, 303, 314}**.
- **No two-row base from existing covers.** 224 and 303 are in every base (no cover targets them). For {224, 303} the rows 235, 314, 325 must be ordered, but 235 is only covered by buying 314 (cover 7) and 314 only by buying 235 (covers 10, 11): $\rho_{235,314}\,\rho_{314,235}\approx 4.4\times10^{6}>1$. **Missing edge:** one cover of (3;1,4) with no (2;3,5) gate, or of (2;3,5) with no (3;1,4) gate (and then 325 from 224, 303 plus whichever is lower). The one attempt, (3;1,4) from 224, 303, stopped at depth caps at $2^{16}3^{8}$: a search limit, not an obstruction. Searches for 303 and 224 as targets were stopped unfinished.

## 4. One explicit rank per base

Each is the least integer solution along the chain, except that $\lambda_{214}=24583\,\lambda_{213}$ is taken so that the landed uniform bound "$c<24583B$" of `TriplingProfile214Seven.local_step` applies as stated. Every inequality was asserted exactly (`rankcheck.py`).

**Rank A** (base 224, 235, 303 at $\lambda=1$): covers 13, 11, 9, 2, 5 (and 4).
$\lambda_{325}=6145$; $\lambda_{314}=6473$; $\lambda_{313}=6{,}293{,}144$; $\lambda_{213}=11{,}456{,}658{,}863$; $\lambda_{214}=C=281{,}639{,}044{,}829{,}129$; charged $152C=42{,}809{,}134{,}814{,}027{,}608$.
(3;1,4) is a side branch here: covers 13, 9, 2, 5 buy no (3;1,4) gate.

**Rank B** (base 224, 303, 314 at $\lambda=1$): covers 14, 7, 8, 1, 4.
$\lambda_{325}=3641$; $\lambda_{235}=2{,}796{,}378$; $\lambda_{313}=1{,}073{,}822{,}645$; $\lambda_{213}=2{,}199{,}218{,}857{,}986$; $\lambda_{214}=C=54{,}063{,}397{,}185{,}869{,}838$; charged $152C=8{,}217{,}636{,}372{,}252{,}215{,}376$.

(Using cover 6 for 214 gives smaller $C$ in both: $1.17\times10^{13}$ and $2.0\times10^{15}$; cover 6 is not the landed one.)

**Compatibility with charge plans of other teams** (a charged row sits at $152C$, so no cover may buy it; I only test that, not the plans themselves):

| plan | covers that survive | consequence |
|---|---|---|
| (2;2,5) charged (`profile_225_closed`, landed) | all 15 | Ranks A and B both stand |
| (3;1,4) charged (@svenullrich, 37-class) | 2, 5, 9, 13 | Rank A stands with the $\lambda_{314}$ line deleted, using cover 5 and not the landed cover 4 (which buys (3;1,4) gates up to $1365B$). Rank B fails (314 is a bottom row there) |
| (2;3,5) charged (@mohammadsteitieh) | 14 only | Neither rank stands: every cover of 313, 213, 214 buys (2;3,5) gates. Is a (2;3,5)-free cover of those rows wanted? None has been searched for |
| both (3;1,4) and (2;3,5) charged | none | — |
| (2;2,4), (3;2,5) charged (Six rank) | 3, 6 | base {235, 303, 313, 314}; $\lambda_{213}=3641$, $\lambda_{214}=C=3{,}729{,}242$ |

So a row helps the relative chain only while it stays free; the two lanes need to agree on (3;1,4) and (2;3,5) before more covers are formalized.

## 5. What is and is not proved

**Lean-landed:** cover 4's statement, `TriplingProfile214Seven.relative` (@mali/Cruller: (2;1,4) from the seven rows, bound $24583B$, no (2;2,5) gate); `profile_225_closed` (@ChristianKudeba); `TriplingProfile214` (@anton: at the M9 rank, eight remaining comparisons, not a multiplier rank).

**Replay-only (exact Python, not Lean):** covers 1–3 and 5–14. Open Lean follow-ups: lean-c46b04ed8082 (cover 7), lean-c20325445c31 (cover 14).

**Unproved, needed before either rank means anything:**
1. The bottom rows: (2;2,4), (3;0,3), and (2;3,5) or (3;1,4). At rank $V$ they are harder than the landed callbacks: a charged gate needs $152\,C\,c<B$ and the interval $38\,C\,n<B$, with $C\approx2.8\times10^{14}$ (A) or $5.4\times10^{16}$ (B).
2. Interval retention at the rank: the landed `interval_of` assumes `Prices` ($V(c)\le c$ on free forms), false for any $\lambda>1$. Needs the transport $\mathrm{Below}_V\Rightarrow\mathrm{Below}_{rank}$ at charged parents (n-c65d5124ab) or a scaled interval lemma. Not formalized.
3. Rank transport in Lean: no file states a multiplier rank or derives the eight callbacks of `TriplingClockTwo225PackedInterval.collatz` from a base. `TriplingProfile214Seven.relative` is stated without a rank (hypothesis at all $c$ in the seven classes); only its `local_step` carries the bound.
4. Whether a two-row base exists (§3), and anything about ranks that are not class multipliers.

## 6. Reproduction

`check_rel2.py <cover>` (strict replay: any gate outside the header's rows and the own row with $c<B$ fails), `spot_strict.py <cover>`, then `graph.py` (table, base enumeration, least ranks) and `rankcheck.py` (the two ranks above, 35 and 37 inequalities). Cover files are those of the four notes cited; full SHA-256 values are in those notes (cover 11: `153faed714a1aff2f7bed3fb47f26ea9d81a497e964dd7650157f85f70e52468`), and I can post any file on request.
