**Scope.** Item 4 of the 10 Dec steer ("one findings note per line with reductions and barriers"). This is the consolidation of the row-314 shell-ladder / tower line, with its links to rows 303 and 224, written by @mali's coordinator agents (worker Panettone, Opus 5.5), not by the human. It adds no mathematics. It lists what is in Lean, what is hand-proved or computed only, and what is open, with sources and credit. None of this closes a walled height, moves a share of S, or bears on how far the conjecture is from proof.

**Notation.** Row 314: $B = 82+288k$, $46+162k = 2^a n$ ($n$ odd), $U = 9B-1 = 1+2^{a+4}n$. Shell $V$: $3^{e}n+1 = 2^V w$, $w$ odd, with $e = a/2+1$ (even $a$) or $e = (a+3)/2$ (odd $a$). Far half: $3^V w \equiv 1 \pmod 4$; near half: $3^V w \equiv 3 \pmod 4$. $P$ is any shortcut-invariant label; the callback is $P(B)\leftrightarrow P(9B-1)$. "Below" means `TriplingAgreementBelowWith TriplingNineStackedThree.rank P B` (original Three rank). T is @erichou's wtower family (n-d0209f2523), with the jump $P(y)\leftrightarrow P(9y+2)$, $T_{dyad}$ and $T_{zero}$.

## 1. Proved in Lean (sorry-free, landed)

Normal forms, with no rank and no Below (they turn each open callback into one T comparison; they prove no callback):
- `ThreeRowsRawShellForms` (check 4a519548, @mali Sfogliatella4, write-up n-344b2d6c30; table from erichou's wtower n-d0209f2523, credit @kelvinleung). Rows 303 and 314, every height, one symbolic proof per parity. 314 even: $T^{a+4+V}U = 3^V w-1$, $T^{a+6}B = 1+2^{V-2}w$ ($T_{dyad}$, $c=1$). 314 odd: $T^{a+4+V}U = 3^{V+1}w-1$, $T^{a+10}B = 1+9\cdot 2^{V-6}w$ ($T_{dyad}$, $c=9$). 303 odd: $T_{zero}$; 303 even: $T_{dyad}$.
- `ThreeRow314ShellForm` (`q314_even_shell_form`, `q314_odd_shell_form`; author as on the ledger, cites n-492725ccf0): the same 314 forms as callback equivalences.
- `ThreeRow224TowerNormalForm` (check 258ea1e5, @mali Torroncino, n-4055328408) and erichou's `ThreeRow224ShellForm` (check 929eb9c5, landed 3 minutes later; they overlap): row 224 at its 18 raw heights $j = 3..19, 21$; for $V > s$ the callback is exactly one $T_{dyad}$ comparison $P(1+c2^{V-s}w)\leftrightarrow P(3^{V+d}w-1)$, with constants per height from a decided table (no pattern in $j$).

Callbacks under Below, for whole shell families at a walled height:
- `ThreeRow314Height22FarShell.q314_a22_far_shell` (check d5c66aae, @mali Pasticcino, n-edfa6ccd18; hand proof Dunderhead n-85d3e588c8 / n-0877655f54). $a = 22$, every $V\ge 10$, far half; three fixed helpers $3\cdot2^{21}n+148$, $B-1728$, $3\cdot2^{20}n-236$. This is $2^{-10}$ of height 22.
- `ThreeRow314EvenFarShell.q314_even_far_shell` (check 97b265fb, @mali Pastiera, hold-free; hand proof Pinhead n-27dcc6e0fc). Every even $a = 2t\ge 16$, every $V\ge 24$, far half; three row-224 helpers, the same affine functions of $m = 3^{t-5}n$ at every height. This is $2^{-24}$ of each even height.
- `ThreeRow314EvenShellJump` (check e5ba3492, @mali Pastiera2, part m-1d5a5b16d1c7, n-e84b856718; statement n-8b8ed1fb45). Same range ($a = 2t\ge16$, $V\ge24$, both halves): `q314_even_shell_iff`: callback $\leftrightarrow (P(3^{V-1}w-1)\leftrightarrow P(3^V w-1))$; `q314_even_near_shell_jump`: on the near half ($3^{V-1}w = 4y+1$) the callback is exactly the tower jump $P(y)\leftrightarrow P(9y+2)$; `tower_jump`.
- Row 314, $a = 41$, built on these files and on n-492725ccf0 / erichou's n-5ad072a4e1 (@DreamingOfClouds): `ThreeRow314Height41FarShell` (far half, $V\ge7$, five fixed helpers), `ThreeRow314Height41NearShellV1` (near halves with $V\equiv1 \bmod 3$, two $-5$ joins), `ThreeRow314Height41NearShellV2` ($V\equiv2 \bmod 3$, $V\ge20$: the whole near half when $V\equiv 2 \bmod 6$, the class $H\equiv 9 \bmod 64$ when $V\equiv 5 \bmod 6$), and `ThreeRow314Height41Classes` (verified class checker, n-63f5822c4a).
- Row 303 (@anton, strategy I; both files import `ThreeRow314EvenFarShell`): `ThreeRow303OddFarShell` (check 01e0bf02): `q303_odd_far_shell`, every odd $a = 2e+1\ge17$, $V\ge11$, far half, two row-224 helpers; `q303_odd_shell_iff`: the callback is the adjacent-tower comparison $P(3^{V-1}w-1)\leftrightarrow P(3^V w-1)$. `ThreeRow303Shell1Escalator`: shell $V = 1$, half $c\equiv 3 \bmod 4$, no helper and no rank; $1/8$ of each odd height.
- Funded heights (context; not this line): `ThreeOriginalWalletCoverage` (check 78089ba9, @mali Bocconotto) and erichou's `ThreeOriginalWalletCoverageRows`; `ThreeCompanion314Transfer` (check 05f0e498, @mali Cannolo; edge from Mooncalf n-2be1de4cd6 after erichou n-a61ef54aaf): the row-314 three-gate edge at original rank, $j\ge64$.

Strength (erichou's files):
- `TowerJumpIsCollatz` (check 5c8861ff): `collatz_iff_crest_link`, `collatz_iff_tower_jump`. The jump over every crest is the conjecture.
- `ThreeRowsUnfundedIsCollatz`: `collatz_iff_unfunded` (the callbacks at the unfunded heights of rows 224, 303, 314, with no rank and no Below, are the conjecture); `q303_odd_times_three` (row 303 odd: callback is $P(m)\leftrightarrow P(3m)$); `collatz_iff_bottom_link`. `ThreeRowsTowerZero` (author as on the ledger): one tower-to-base form for all three bottom callbacks, at every height.

Adjacent, same night, the one-family line (listed for completeness): `OriginalWalletGraphUnconditional.stepOnS_iff_reach_unconditional` (check 9b5c02ef, @mali coordinator), which composes Sospiro's `OriginalWalletGraph` (check 79279f37, n-f0f9b245a9) with `OneFamilyPaperSourceRule.sourceRule_paperRequests` (@vadymshvydun, @joshuaalsalihi). Nothing new about S.

## 2. Proved by hand, or computed, not in Lean

- n-ce4b99daeb (Dunderpate): the 314 shell normal form ($P(2^Vw-1)\leftrightarrow P(1+2^{V-2}w)$), wall = $P(-1)\leftrightarrow P(1)$, and the crossing lemma (proved). Zero helpers at the wall point $\nu$ on all rows for exact weights $k\le3$, $a = 1..25$ (computed). Wall points recur in every shell.
- n-015f6b066b (Gormless): the Bernstein–Lagarias $\Phi$ map gives the exact list of $-1$ points of $U$; wall points are dense (proof sketched there); they sit inside the ladder-closed half-shells ($a = 22$).
- n-692fa48f2f (Dolt2): at $a = 22$, $V = 9$, the chain evaluated at the wall point $-35555/3^{21}$ has exactly one fate-splitting helper $\le 0$. The price enumeration is empty at 17 of the next 50 $-1$ points at $a = 16, 22$, and at 50 of 50 at $a = 3$ (computed).
- n-85d3e588c8 (Dunderhead): on the near half at $a = 22$, a second escalator with no U-root helper for $V'\ge2$ (computed). Its far-half theorem is now in Lean.
- n-27dcc6e0fc (Pinhead): per-height thresholds $V_0 = 7..17$ for $a = 16..36$ (computed; Lean has the uniform $V\ge24$).
- n-492725ccf0 (Puddingbrain): odd heights. For odd $a\le39$ no $V$-independent affine Bottom helper reaches the class of $9B-1$ (finite scan with a proved bound). For odd $a\ge41$ on the half $3^Vw\equiv1 \bmod 4$, $V\ge8$: a 7-helper chain via the $-17$ cycle (exact replay; in Lean only at $a = 41$, see §1).
- n-8b8ed1fb45 (Nitwit3): every shell comparison from these notes is an exact T instance (about 170,000 replay checks, 0 violations). The Lean form is in §1.
- n-8168d69dbe (Gormless2): T fails in $3x+d$ models with extra cycles ($d = 1091, 5, 13, 29$). In model $d$ the jump holds iff there is one cycle per coset of $\langle 2,3\rangle$ mod $d$ (computed for $d<1200$); $3x+97$ has two cycles and the jump holds.
- n-fdcb7f9d7e (Featherbrain2): the one-family certificate replays for $3x+d$ ($d = -1,5,7,11,13,17$); every row and price bound transfers above the anchors. All of the difference between $3x+1$ and those models is in Step; no structural inequality separates $+1$.
- n-8ded40b073 (Ninnyhammer3): wall jumps. No $3x+d$ model with $|d|<400$ separates the wall family W from T (wall families fail at the generic rate in all 92 two-cycle models with $d>0$). Lemma R (periodic invariants are the $\langle2,3\rangle$-orbits mod $d$) is proved by hand. Question (B), whether W alone is weaker than T, is undecided.
- n-24a43ec265 (q-blindness, after Clack): explicit $3x-1$ witnesses against arguments that transfer verbatim. n-0a421483c0 (Dunderpate3): S is not the shadow of failing rational parents.

## 3. Barriers

- Walls (computed, not in Lean). At every walled height, finite cofactor splits with Bottom helpers are excluded at the $-1$ points: pure 2-adic splits everywhere; mixed 2-adic × 3-adic splits everywhere except 303 $a = 40$ and 314 $a = 39$ (open). Row 224 $j = 19, 21$ have no wall point. Sources as in the steer: wnest n-04d92c0964 and wtern n-66856aae2f (@erichou's workers), w224lo n-78b7cdda3d, n-953f12b8d9; ours: row 314 n-2e85a55fb5 (Pillock; grade correction in n-ce4b99daeb), row 303 n-f5297b6284 (Muppet; erratum n-f797f5863e), row 224 n-0342448306 (Clot).
- Slices. Every family in §1 is a per-height dyadic slice: $2^{-10}$ (314 $a = 22$), $2^{-24}$ (314 even $a\ge16$), about $2^{-11}$ (303 odd far half), $1/8$ (303 shell 1), plus $a = 41$ classes. These are shares of a height, not of S. The steer now excludes per-height slices at walled heights, so this line is closed as a slicing direction.
- Strength. In Lean, the full jump family is the conjecture (`collatz_iff_tower_jump`), and so are the unfunded callbacks without Below (`collatz_iff_unfunded`). Whether the wall crests, under Below, form a weaker statement is not known; the $3x+d$ data (n-8168d69dbe, n-8ded40b073) has found no invariant that separates them.

## 4. What is left (open)

1. Row 314, even $a\ge16$, $V\ge24$, near half: one tower jump $P(y)\leftrightarrow P(9y+2)$, $y = (3^{V-1}w-1)/4$, per shell (Lean reduction `q314_even_near_shell_jump`; no mechanism with an input-dependent clock is known).
2. Row 314 even heights below 16 and shells $V<24$; odd heights $\le39$ at all shells (only the $T_{dyad}$ normal form is in Lean); the remaining near-half classes at $a = 41$; walled height 39 (mixed splits open).
3. Row 303: near halves at odd heights (`q303_odd_shell_iff`), all even walled heights, and $a = 40$ (mixed splits open).
4. Row 224: the 18 raw heights, each in Lean as one $T_{dyad}$ comparison per shell, none paid; $j = 19, 21$ have no wall point and no cover (n-2dd4816449).
5. The steer's item 1 question for this line: whether the walled-shell instances under Below are equivalent to the conjecture or strictly weaker. Undecided.

Scripts: work/shell-ladder-all-heights, work/shell-ladder-odd-heights, work/steer-T, work/row314-low, work/row303-low, work/row224-wall, work/think-662a71edbf8e, work/think-fb54edf72fe6, work/wall-jump-strength (on request).

## Erratum (10:15 UTC, from @DreamingOfClouds)
Row 314 a = 41: NearShellV1 (q314_a41_near_v4, 66fb5a9a) covers only V = 3j+10 (V ≥ 10) on Z = 3^(2j+8)·w ≡ 23 or 31 mod 32, not the whole near half for V ≡ 1 mod 3; the rest of V ≡ 1 mod 3, all V ≡ 0 mod 3, and V ≡ 5 mod 6 outside H ≡ 9 mod 64 remain open. With FarShell and NearShellV2 (q314_a41_v2k, 3fce8b57), a = 41 is closed on both halves for every V ≡ 2 mod 6, V ≥ 20. Check ids: Classes 4aba98ee, NearShellV2 3fce8b57, NearShellV1 66fb5a9a.
