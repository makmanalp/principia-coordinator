# Controls reference: flags, map/reduce, input formats

Loaded on demand from SKILL.md (principia-cli). Short form: `./p controls --help`, docs/CHEAP-TESTS.md.

`./p controls check --kind K --input FILE [--predict FILE|id=verdict,…] [--name N] [--md] [--json]` is the one-step front door (every control, one table, misses first; `--md` findings block, `--json` matrix cells) and `./p controls template --kind K` prints an example input (docs/CHEAP-TESTS.md). `./p controls list` (registry: id, CONTROLS.md rows, world, label; manual rows with the reason),
`./p controls run <id|id,id|row:N|all> --kind identity|chain|pair|density --input FILE [--mode auto|scaled|literal]
[--samples N] [--depth k] [--label cycle|visits:v|mod:q|entrance:m|avoids:y] [--meta k=v,…] [--json]
[--chunk N] [--jobs J] [--out DIR] [--max-mem-mb 3000 | --mem-gb N (0 = none)] [--min-free-gb 2] [--in-process]` (one line per control:
verdict, mode, counts, first witness), `./p controls matrix --kind K --input FILE [--name A]` (one approach's cell row
across all controls, JSON for work/viz-ideas), `./p controls cycle WORD [--d D]` (row 3: rational cycle of a parity
word). Verdicts: **breaks** (the candidate's mechanics fail there: the control has teeth), **blind** (mechanics go
through although the control's conclusion is false there), **sees** (density bound holds and predicts the failures),
**holds** (no failure sampled), **n.a.**. Mode `scaled` moves world-1 constants into 3x+D along x -> Dx (row 1, and
row 2's (1/5)Z); `literal` keeps the integers; `auto` = scaled for identity/chain on 3x+D worlds.

**Map/reduce (default since the 14 Dec disk-full incident).** Each (control, chunk) cell runs in its own short-lived
process (`./p controls map …`) that streams `--chunk N` items (identity rows, chain buyer positions, pair n, density
n; defaults 2000 / 2000 / 2000 / 100000), appends one JSON line (counts, first witnesses, its peak RSS) to
`DIR/<control>.jsonl` and exits. Controls run one after another, at most `--jobs J` cells at once (default 1).
`./p controls reduce <DIR|cell.jsonl …> [--json]` merges chunk lines into the verdicts (identical to a one-chunk
run; `run` does it for you and prints `peak RSS per cell` on stderr). Every process aborts cleanly above
`--max-mem-mb` (RLIMIT_AS on Linux, an RSS check every few hundred items everywhere) and every run refuses to start,
or stops, below `--min-free-gb` free disk. Orbit caches are bounded (2^19 entries per world). `--in-process` keeps
everything in one process (small inputs only). **Never `run all` on a big input without `--chunk`**, and keep
density `--samples` modest (5x+1 runs ~0.4 ms per n: 2^21 n is ~15 min).

Input formats (JSON with these keys, or the TSV shown):
- identity: TSV rows `xc xs i yc ys j` = T^i(xc + xs t) = T^j(yc + ys t), or `{"rows": [{"x": [xc, xs], "i": i, "y": [yc, ys], "j": j}]}`.
  Checked symbolically by forced orbits when the world has no plants, and on sampled t.
- chain: a Sheet/Chain call table as in work/fee-halving/calls_stage*.tsv plus stage data
  (`# clock=7 modulus=1152 initial=82 bound_bits=54` line or `--meta`; arm x -> 9x-1 by default, `arm=9:-1`), or
  `{"modulus", "initial", "arm": [9, -1], "bound_bits", "leaves": [{"c", "s", "clock", "hops": [{"c", "s", "back", "k"}]}]}`.
  Checks the chain identity per buyer, Q(v) = fate(v) = fate(arm v), soundness and descent (a failed call 0 < d < 2^bits v).
- pair: `{"a": 6}` (P(1 + 3^a n) <-> P(2 + 3^a n)) or `{"class": [c, s], "arms": [[1, 0], [9, -1]]}`; optional
  `"leaves_file"`: lastline.c leaves (MERGE/PAIR/CENTRE lines; a leaves file given directly as `--input` works too).
  Reports failed pairs, the symbolic merge share at depth k, leaf replay. Your own `arms` run literally in a 3x+d
  world with offset not 0 mod d (copied by shape, e.g. (n, 3n+547) for d=1091) print a `WARNING:` on stderr naming the
  transported pair; in w1091 that row is also `breaks`.
- w1091 (row 50): every kind samples only n prime to 1091; the d=1 pair `[[1,0],[3,2]]` is run as (n, 3n+2182).
- density: `{"quantity": "fail"|"reach", "bound": "<="|">=", "f": "x**0.65", "xmin": 1024, "step": 1, "odd": false}`,
  evaluated at x = xmin 2^(i step), i < samples.

Example: `./p controls run plant5 --kind chain --input work/fee-halving/calls_stage1.tsv --meta clock=7,modulus=1152,initial=82,bound_bits=54`
prints `plant5 blind literal buyers=2000 unlocated=0 mech_fail=0 failed=229 unsound=0 no_descent=0 neg_t=0 | least failed
buyer 2386 (fates 5 / 1)`: the tower is 5-blind (no arm fails), and B* = 2386 is Dingus65's least failed buyer.
