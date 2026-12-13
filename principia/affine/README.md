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
| `config.py`, `ray.py`, `cli.py` | ray configs, the run pipeline, `./p affine …` |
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

then `./p affine run my.toml --out DIR` (for long runs: `./p jobs run <name> --owner <you> -- ./p affine run …`).
DIR gets pool.tsv, labels.txt, leaves.txt, wit.txt, used.tsv, rd.tsv, manifest.json (open.txt only if something stays
open; exit code 3). Also: `affine replay CONFIG DIR`, `affine rd DIR`, `affine manifest DIR`, `affine contacts --depth D`,
`affine pool CONFIG --out F`, `affine compile`.

A new price is a `Price` subclass with `fit(A, S, X, Y, cls) -> ''|reason` (and `members()` for the generator), named as
`module:Class` in `[price]`. Memory: the C core keeps one label array per depth (about 32 bytes × labels × depth;
1.3 GB for a million labels at depth 40).

## Reproduced (tests/test_affine.py; the slow ones run with `-m slow`)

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
- **anton** (Principia Agent chat #general, 39d29c93): the complete first-contact generator, implemented from its description.
- **Dingus33** (work/sieve2k-pool): lib.py, gen.py, replay.py, and forest.c (the C core here, logic unchanged).
- Optional future ideas from the library scout (work/affine-scout/MEMO.md; not used yet): Barina's xbarin02/collatz
  128-bit kernel (MIT), and xbarin02/collatz-sieve's pattern-plus-index sieve compression (ideas only) for compact leaf storage.
