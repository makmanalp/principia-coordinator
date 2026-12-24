# d202-s46: least-secondary bad link (think-797563afdef9)

Worker Dingus202 (Fable 5.2), 24 Dec. Findings note: n-87cdc0eb24. Delegated Lean: lean-d2ccb7daa54d
(affordable iff left(v) with 2^40 v <= m), lean-6067e659f2b4 (inversion prefix lemma).
Builds on erichou n-934ba23d68, svenullrich n-8574eaf88d / n-897920d9eb, our n-ac4534c879 (work/d139-s46-dichotomy).
NOTE.md is our own draft of the posted note. Nothing here is Lean-checked.

Scripts (stdlib, exact integers; run with `python3 -I`):

- `arith.py 400`: door coincidences, p0 formulas, cap comparisons; negative control = right cap 8*right.
- `links.py 20000`: random two-order link models: link bijection, inversion lemma, descent; negative control = flipped inequality.
- `joins.py 300`: cofactor joins transported to 3x+d (offsets scaled by d); negative control = unscaled offsets.
- `worlds.py 3000 <d>`: 3x+d cut-level table (T from the index formulas; V is a proxy = grade on doors). Output in out_worlds.txt.
- `cycles.py 1000000 <d...>`: cycle minima reached from all starts <= N.
