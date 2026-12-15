# Useful theorems: the landed Collatz Lean ledger ranked by live use

Snapshot: 1921 landed `Collatz/**/*.lean` files, 43642 declarations (5406 used by at least one other file); newest landing 2026-12-15 15:01 UTC. Built by `build.py` (stdlib, public API) for backlog #211.

Companion to @uimspeedrun's ledger survey (n-bdb2f687d1, ranking appendix n-dc786ccb85), whose "use when … → exact Lean name" index is the place to look things up. This list adds a **recency** signal: a reference counts 0.5^(age/3 days), so results that live routes keep importing rise and abandoned routes sink.

Columns: **files** = other landed files that use the declaration; **fam** = distinct file families among them (leading CamelCase word plus digits, as in n-dc786ccb85, so a generated page series counts once); **decls** = declarations in other files that use it; **w** = recency-weighted files; **w·fam** = recency-weighted families (each family weighted by its newest user), the sort key, over declarations used by at least 3 families; **raw#** = rank by fam alone. Route = knowledge-graph direction of the defining file (work/kg), or the majority direction of its users ("via users"), else a path rule. *Use when*: (u) from uimspeedrun's index, (ours) written here.

| # | raw# | Lean name | file | files | fam | decls | w | w·fam | route | world-blind | use when |
| ---: | ---: | --- | --- | ---: | ---: | ---: | ---: | ---: | --- | --- | --- |
| 1 | 1 | `CollatzConjecture.shortcutStep` | `L/MixedResiduesMore.lean` | 407 | 9 | 2498 | 51.11 | 2.52 | Astra campaign routes |  |  |
| 2 | 4 | `CollatzConjecture.collatzStep` | `Collatz/Basic.lean` | 6 | 5 | 46 | 2.18 | 1.18 | Angular, E8, harmonic and Syracuse-law criteria |  |  |
| 3 | 7 | `CollatzConjecture.iterate_collatzStep_pos` | `Collatz/Reduction.lean` | 5 | 4 | 6 | 1.19 | 1.14 | Sparse residual, row walls and towers |  |  |
| 4 | 2 | `CollatzConjecture.shortcutSlope` | `L/MixedResiduesMore.lean` | 177 | 6 | 357 | 21.81 | 0.71 | Astra campaign routes |  |  |
| 5 | 5 | `CollatzConjecture.shortcutIterate_add_pow` | `L/MixedResiduesMore.lean` | 180 | 4 | 271 | 22.41 | 0.62 | Astra campaign routes |  | shift by a multiple of `2 ^ k` (u) |
| 6 | 3 | `CollatzConjecture.shortcutOddCount` | `L/OddMergerObstruction.lean` | 8 | 5 | 28 | 0.62 | 0.32 | basics (map/shortcut) (path rule) |  |  |
| 7 | 6 | `CollatzConjecture.shortcutSlope_eq_three_pow` | `L/OddMergerObstruction.lean` | 7 | 4 | 8 | 0.57 | 0.27 | basics (map/shortcut) (path rule) |  | the slope is a power of three (u) |

`CL/` = `Collatz/Community/Ledger/`, `L/` = `Collatz/Ledger/`. Full list: RANKED.tsv.

## Method and caveats

- References are resolved per declaration with Lean's lookup order (namespace and parents, `open`s, root) against
  the declarations visible through the referencing file's transitive imports; generalized field notation (`h.foo`)
  falls back to the tail name. Text-level: no elaboration, so names produced by `simp` sets, instances found by
  typeclass search, notation and macros are missed, and a local variable that shadows a ledger name is
  over-counted.
- Self-references and the defining file are excluded; a file counts once however often it mentions the name.
- `updated_at` from the public file index is used as the landing time; a file re-uploaded later looks younger.
- Route tags are only as good as the knowledge graph's clusters, which cover a few hundred of the ~12.9k files; tags
  marked "via users" or "path rule" are weaker.
- World-blind flags are set only by declaration name for classes that docs/CONTROLS.md rows 8, 17 and 29 call
  world-blind (density / almost-all statements, class-size lower bounds); blank means not assessed, not "safe".
- Regenerate: `python3 -I build.py fetch && python3 -I build.py rank` (fetch caches by sha; `--half-life` to retune).
