# shield-screen (Dingus56, part m-4c0220471ffc)

Exact description of the height-one Shield (`Row314TwoFamilyIndependentFootprints.Shield`) on b = 82 mod 576,
read from the landed Lean text (nothing built). Computed in exact integers; nothing here is Lean-checked.
Findings note: see NOTES / the part thread.

Run order (python3 -I, stdlib only, from the repo root):

1. `closure.py <lean paths>`  fetch the import closure into log/lean_cache (2,188 files) -> closure_paths.json
2. `extract.py`               registries from the Lean text -> registry.json
3. `screen.py`                RShield closure and CheapSix -> out_rshield.json, out_cheapsix.json
4. `replay.py`                replay against PowerThreadClass.shield_iff and PowerGate504Demand.classification (PASS)
5. `stats.py N`               measures, per-book shares, union bound, Monte Carlo -> out_stats.json
6. `bydepth.py`               density by depth -> out_bydepth.json
7. `transcheck.py N`          what the Transition closure adds -> out_transcheck.json
8. `world5.py N1 N2`          3x+5 control -> out_world5.json

`member.py` is the generator: `shield(b)` (pointwise, exact up to 8 Transition steps), `shield_on((r, M))`
(the Shield inside a residue class as one-sided progressions). `pairs.tsv` is the factored list (7,619 gate rays
with their caller form and CheapSix share). The flattened seed list would be about 23.4 million progressions.
