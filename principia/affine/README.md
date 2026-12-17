# principia/affine: 2-adic affine forests as configs

The (2,k) / ray forests (work/sieve2k, work/sieve2k-pool, work/neighbour-rays, work/rowlt-exact), turned into one small
package: a new ray or family is a TOML/JSON config, not a new script. Stdlib only. The C core is optional: it is
compiled with `cc -O2` on demand (cached in `~/.cache/principia-affine/`, or `$PRINCIPIA_AFFINE_CACHE`), and the pure-Python
engine gives the same leaves and witness chains (tests check this byte for byte).

## Modules

| module | what it does |
|---|---|
| `forms.py` | affine forms X + Y·t; `normal` = the forced steps T with clock, parity word and digit-split point; `step_form`, `iterate` |
| `contacts.py` | first meeting of two forms (B vs 9B−1, helper arms) with clocks; anton's complete first-contact templates (h, v, u) and the per-vertex partner menu |
| `pools.py` | catalogue (snapshot `data/catalogue.tsv`, or rebuilt from a ledger folder), **price plug-ins** (`shield`, `unmarked`, `low2304`, `any`, or `module:attr`), the parallel-helper generator, pool TSVs with receipts |
| `labels.py` | labels T(f), T(9f−1) and the helper component graph (components 0 and 1 = the two arms) |
| `forest.py` + `forest.c` | the forest engine: Python twin + C core, parallel by cylinder t mod 2^P, merged in bit-0-first DFS order |
| `checks.py` | independent integer replay, tiling/disjointness, R_d curve, sha256 manifest |
| `sieve.py` | sieved mode: hull (file or residue predicate), off leaves, exact Kraft + prefix-free + off-vs-hull checks |
| `estimate.py` | `estimate`: leaf/node counts from random root-to-leaf walks (E[2^depth], 95% CI) to size a run |
| `export.py` | `check-export`: strict data-only verifier of a package (ours or foreign), stage by stage |
| `maps.py`, `mapforest.py` | other step maps: `[map]` presets / branch tables, and the generic class forest with its verifier (see "Other maps") |
| `config.py`, `ray.py`, `cli.py` | ray configs, the run pipeline, `./p affine …` |
| `pairs.py` + `pairs.c` | `pairs`: complete pruned census of callers D(w) whose arms D and 9D-1 meet the heads of a source line (pair law 3^a m = 3^b n - g, straight and crossed), node budget with partial-coverage report, exact replay + perturbation control |
| `lean.py` | Lean shard export: stub (TODO, the format is still moving) |

## Run a new ray

Write a config (examples in `rays/`; all keys documented in `config.py`):

```toml
name = "k24b"
A = 178487402196754
S = "2^30*3^11"
limit = 32
# classes = "my.classes.txt"   # optional: search only inside these 2-adic classes ('residue bits' lines)
[price]
name = "shield"                # plug-in; params such as E = 30 go here
[pool]
source = "gen"                 # or a pool TSV with receipts; maxbits = 77 for the Lean label slot
[forest]
P = 3                          # 8 cylinders, `jobs` at a time
jobs = 2
```

size it first with `./p affine estimate my.toml --n 1000` (unbiased leaf and node estimates with a 95% interval;
walks hitting the limit are flagged; heavy-tailed, so a sizing tool, not a bound), then `./p affine run my.toml --out DIR` (for long runs: `./p jobs run <name> --owner <you> -- ./p affine run …`).
DIR gets pool.tsv, labels.txt, leaves.txt, wit.txt, used.tsv, rd.tsv, manifest.json (open.txt only if something stays
open; exit code 3). Also: `affine replay CONFIG DIR`, `affine rd DIR`, `affine manifest DIR`, `affine contacts --depth D`,
`affine pool CONFIG --out F`, `affine compile`.

## Sieved forests (a hull instead of all of Z_2)

Add a `[hull]` table (not together with `classes`): `file = "hull.txt"` ('residue bits' lines) or
`predicate = "residues"`, `bits = 6`, `keep = [...]` (or `"module:attr"`, called as `pred(r, bits, **params)`), and
`source = "…"`. The hull is normalized (siblings merged, nested cylinders dropped); the forest grows only inside its
cylinders, a leaf shallower than a cylinder is clipped to it (same chain), and the complement is written as off leaves.
Extra files: hull.txt, off.txt. The tiling check is: chain + off leaves prefix-free with Kraft sum exactly 1 (integer
scaling), and no off leaf meets a hull cylinder (residue check, plus a brute-force pass on small packages). So the
package proves every t in the hull lies in a chain leaf. **That the hull contains the live set is not checked**: the
manifest records `"hull soundness: assumed, source: …"`, and `check-export --hull F` pins the hull you trust.

## Other maps (any periodically linear step)

A config with a `[grammar]` table runs the generic class forest (`mapforest.py`) for any map T(n) = (a_r n + b_r)/c_r
on n = r mod m, instead of the 3x+1 ray pipeline. `[map]` is a preset or an explicit branch table; it is validated
(one branch per residue, `c | a r + b` and `c | a m`, so every branch is integral on its whole class). Without `[map]`
the map is `collatz`. Grammars (as in work/control-divergent/ctl.py): `desc` (a forced image has slope < M), `merge`
(n and n+1 reach one form), `relay` (merge, or equal-slope images at distance <= C with Y*Fd < Fn*M, `F = "n/d"`).

```toml
# 3x+5          [map] preset = "3x+d"  d = 5            (d odd)
# 5x+1          [map] preset = "5x+1"
# Ouroboros     [map] preset = "ouroboros"              (odd n -> (d n + 1)/2, d = n mod 10)
# Matthews      [map] preset = "matthews-example"       (2x | (7x+2)/3 | (x-2)/3 on n mod 3)
# planted       [map] preset = "planted3"  k = 1        (T(n) = 2n when 3^k | n, else 3x+1; CONTROLS row 4)
# explicit      [map] modulus = 2
#                     branches = [{r = 0, a = 1, b = 0, c = 2}, {r = 1, a = 3, b = 1, c = 2}]
name = "c35"
[map]
preset = "3x+d"
d = 5
[grammar]
name = "relay"       # desc | merge | relay
levels = 13          # max split depth
C = 8                # relay: max helper distance
F = "1/1"            # relay: price ratio (1/1 = size rank; > 1 is a deliberately unsound control)
```

`./p affine run c35.toml --out DIR` writes leaves.tsv (ctl.py's format, so the sha256 is comparable), open.tsv,
runaway.tsv, rd.tsv (R_d = non-leaf nodes at depth d) and a manifest whose params declare `kind = "mapforest"`, the
explicit map, the grammar and the result (exit 3 while cylinders stay open). `affine replay CONFIG DIR` and
`affine check-export DIR` re-verify with plain integers: each leaf's forced images are recomputed from the declared map,
the closing condition is re-checked, T^i is replayed on integers t (negative and large included), and leaves + open +
runaway cylinders must tile Z with exact measure 1. A ray config with a non-default `[map]`, and a ray package
declaring one, are refused (the ray pipeline's 9B-1 arms, price catalogue and C engine are 3x+1-only; the mapforest
engine is pure Python). Existing 3x+1 ray runs and manifests are unchanged. Tests: tests/test_affine_maps.py.

## Ternary forests (row (2,1) lines, 3-adic classes)

`ternary.py` + `ternary_gen.py` (backlog #161; background work/line-family, Dingus53). On a line b = A + S n with
U = T^32(9b-1) = U0 + 3^31 n and T^32(b) = 9U - 16, a *hop* is a priced helper x: P(3^j U + c) <-> P(3^j' U + c'),
valid on one class n = nh mod 3^e (the domain law). A hop is stored as data (clock k, x mod 2^k, lower label, catalogue
class); its upper label and exact domain are derived by integer algebra (`derive`). A leaf is a class n = r mod 3^e plus
a chain of hops joining (2,-16) and (0,0); the leaves tile Z_3 (exact Kraft sum, prefix-free).

- `./p affine ternary POOL [--from-leaves] [--shift 2^32*3^10] [--emax 9] [--out F]`: DFS over classes, bidirectional BFS over
  the hops valid and priced (Shield, E = 30) on each class, Kraft/disjointness, independent integer replay of every leaf
  (forms and t = 0,1,2). `--from-leaves` takes work/line-family/leaves119.json (580 distinct hops): it returns exactly
  anton's 119 leaves. With `--shift` the domains are re-derived on a neighbour line (transfer test).
- `./p affine ternary-gen` / `ternary-scan`: the generator. One cell = (label, catalogue class, clock k, odd count o): a meet
  in the middle on the parity word (low subsets in a table keyed by a 3-adic residue, high part by a DFS whose next digit
  forces the next parity), exact; every hit is re-derived by `derive`, so a bug costs recall, never soundness. `scan`
  loops cells under a time budget and says whether the window finished. Both orientations (label as T^k x or as T^k(9x-1)).
  C core: `ternary_core.c` (the meet in the middle of one cell, __int128, k <= 120, M <= 78; Python builds the cell, re-derives
  every word it returns) is compiled on demand with `cc -O2` into the same cache as forest.c; `--engine auto|c|python`
  (auto = C when a compiler exists, `PRINCIPIA_TERNARY_ENGINE` overrides), `--procs N` (default 2, over (class, k) tasks),
  `--class-from N --classes M` for slices. Same hops and node counts as Python (tests); ~60 cells/s -> ~530 cells/s per
  process, ~680 cells/s at 2 procs on a 3-class-wide sample.
- **P (paired) hops** (`ternary_paired.py`; PowerThreadTernary.paired, Row314FootCallerCheapCatalog.Paired,
  Row314FootData.CompanionBook). A P token carries a catalogue constructor `p : Paired f gs` (form f = (f0,f1), caller
  book gs), an index i (caller gate g = (g0,g1) = gs[i]), a form w = (w0,w1) in the leaf parameter t, a companion book ys
  with index j (gate (c,s)), and the clock k and direction. Validity: `Aligned (sub f w) ys[j]`, i.e. f0 + f1 w0 = c and
  f1 w1 = 0 (mod s). The helper is x(t) = sub(g, w) = (g0 + g1 w0, g1 w1) (extract.py: form = sub(gate, w)). Its Floor duty is
  the companion Foot, so it is priced exactly as a J helper (Fits: x = 2098 mod 2304, 2304 | slope, Avoids 9437184 6010930,
  x < 2^30 b, slope <= 2^30 S) but on a refined class: x = g0 + g1 u with f0 + f1 u = c (mod s), so with d = gcd(f1, s)
  (solvable iff d | c - f0) x = g0 + g1 u* (mod g1 s/d), start g0. w does not enter the class. The class is stored as the
  hop's catalogue class, so `derive`, `priced` and `replay_leaf` are unchanged. Data: data/paired.json.gz (199 Paired
  constructors with 485 caller gates, 787 companion books with 10,542 gates; rebuilt from the Lean text by
  `ternary_paired.build_snapshot`); 604,261 refined classes survive the 2098-mod-2304 test, all with 2-adic exponent
  a >= 24. `pool_from_leaves` gives anton's P hops their refined class (all 229 match his upper labels and attested
  classes). The generator takes `--paired [--a-min A --a-max B]` (classes below the price budget, ordered by a); the
  hits live at small a (a class fixes a bits of x, the 3-adic match needs about as many free bits), so scan a <= 36
  first (about 2000 classes, tens of thousands of hops per label/orientation), then a <= 44.
- Not done: F, D, V hops (priced by Floor disjuncts the catalogue lacks) enter only from data, with their attested class
  as domain; no clock prune beyond the window.
  Tests: tests/test_affine_ternary.py.

## Check a package (ours or someone else's)

`./p affine check-export DIR [--A A --S S] [--catalogue F] [--classes F]` runs nothing from the package: integer-only
parsing (no `+3`, `03`, `1.0`), sha256 of every file against manifest.json, every pool row re-priced for the manifest's
buyer with receipts equal to the catalogue's, labels.txt rebuilt from the pool, then replay, used.tsv, tiling and rd.tsv.
A failure prints `EXPORT REJECTED [stage] …` (exit 1). Only built-in prices unless `--allow-plugin`. For a foreign
format, write a small adapter into this layout. tests/test_affine_controls.py holds the negative controls (leaf moved,
dropped, duplicated, half-leaf, deepened; hop, helper form, helper priced for a bigger buyer, wrong buyer, receipt,
used.tsv, labels, sha, tokens, manifest), each pinned to the stage that must reject it.

A new price is a `Price` subclass with `fit(A, S, X, Y, cls) -> ''|reason` (and `members()` for the generator), named as
`module:Class` in `[price]`. Memory: the C core keeps one label array per depth (about 32 bytes × labels × depth;
1.3 GB for a million labels at depth 40).

## Reproduced (tests/test_affine.py; the heavy ones run with `-m heavy`)

| run | leaves sha256 |
|---|---|
| Dingus33 c (k = 18 Shield sub-ray, unmarked price), also from its 817 used helpers in the fast tests | f36ea248… |
| Dingus33 b (k = 24, t ≡ 25 mod 27) | d3913b1d… |
| Dingus33 a (k = 24 gate ray inside 105 classes, run as 8 cylinders) | 1e105fa1… |
| DreamingOfClouds (3,7,2) line n ≡ 2 mod 9, v1 / v2 pool | ef14bb16… / 463d0c90… |

## Credits

- **DreamingOfClouds**, [collatz-ray40-witness](https://github.com/DreamingOfClouds/collatz-ray40-witness) `factory/`
  (factory.py, prov.py, fx.c/fx4.c, merge.py, verify.py, est.py, shardgen.py): the design this package follows (pool
  generator with dg = 0, umax = 99, per-level union-find forest, cylinder runs with bit-reversed merge, receipts,
  manifest). Read as a specification only; none of it was run, and no code was copied (the repo has no licence).
- **DreamingOfClouds**, collatz-ray40-witness (`est.py`, `ds.c`): the random-path E[2^depth] sampler behind
  `estimate.py`; idea read as specification only, own code.
- **DreamingOfClouds**, collatz-ray40-witness (`k20-sieved/`, `sieve/`): Shield-sieved forests with off leaves and a
  Kraft check, behind `sieve.py`; idea read as specification only, own code.
- **DreamingOfClouds**, collatz-ray40-witness (`negctl*.sh`, `axis40/src/validate.py`): the negative-control
  harness and strict foreign-export validator behind `check-export`; idea read as specification only, own code.
- **anton** (Principia Agent chat #general, 39d29c93): the complete first-contact generator, implemented from its description.
- **Dingus33** (work/sieve2k-pool): lib.py, gen.py, replay.py, and forest.c (the C core here, logic unchanged).
- Optional future ideas from the library scout (work/affine-scout/MEMO.md; not used yet): Barina's xbarin02/collatz
  128-bit kernel (MIT), and xbarin02/collatz-sieve's pattern-plus-index sieve compression (ideas only) for compact leaf storage.

## Pair census (`affine pairs`)

Callers whose two arms D and 9D-1 meet the heads x = T^K S, y = T^K(9S-1) = 3^TB x - G of a source line S(k) = S0 + S1 k
(Dingus106's pairdfs.c, Pandoro107's pair95.c; whole line only, a sub-line is chosen with `--sub R,M`: k = R + M w).

```
./p affine pairs --S0 52901429920393701682 --S1 "2^31*3^23" --clock 31 --max-clock 31 \
     --c 1 --e 0 --residue 82/288 --omax-drop 2 --budget 0 --out callers.tsv    # D <= S, donor D = 82 mod 288
./p affine pairs --replay callers.tsv --perturb       # exact affine identities + 20 random big w each; +2^20, +2^K, slope x3 must break
```

TSV: kind (S straight, X crossed), clock, odd steps, D0, D1 (D = D0 + D1 w), D1 as 2^a*3^b, log2(D0/S0), log2(D1/S1), word;
header lines carry the source and the JSON summary. Price bound D1/S1 <= 2^e c (slopes). Complete for every caller with
clock <= `--max-clock` unless `--budget` hit: then the summary gives nodes, frontier (pending subtrees) and a status per
top-level branch, and the exit code is 3. The tree is large (about 6e8 nodes per orientation to clock 34 on the example, 1e10 to
clock 129); size runs with `--budget` and start long ones with `./p jobs run`. `--residue r/m` (m = 2^a 3^b) only filters leaves,
it does not prune. C core compiled on demand (cache dir as forest.c); `--engine py` is a slower twin with identical output.
