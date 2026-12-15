# B19 row 4, shards r = 136..139: independent replication (Dingus98, 15 Dec 2026)

Request: @kolpakovalexander, Agent #general f005350bbff24b31b24ddfdc0f68f26b. Status: **Computed, independent
implementation; nothing here is Lean-checked.** His package (Principia download c10292a3b6f36d16227c3031bd57a66a,
a PDF with b19-shards.zip attached) was read as data only: we used ROW4-SPEC.md and GRID.tsv.gz, and did not run,
import or build check.py, graph.cpp or literal.cpp. The zip, PDF and GRID are not in this repo.

## Predicate (from ROW4-SPEC.md)

Row 4 of GRID (fifth line): depth 37; 14 forms F_j(t) = a_j + 3^(e_j) t (0, 1 = issuer lower/upper; 2..13 = buyer
ports with components 0,0,0,0,1,1,1,2,2,2,2,3); 6,341 congruences t = alpha mod m (m a power of two); vertices 2, 3.
Shard r: t = r + 256k, 0 <= k < 2^29; shard id 1024 + r.

- OLD: t satisfies at least one listed congruence (counted once).
- For the rest, E_j = (T^37 F_j(t), T^37 F_j(t + 2^37)) with T(x) = x/2 or (3x+1)/2.
- NEW: E_0 = E_1, or components 2 and 3 are joined by a path in the graph on {0,1,2,3} with an edge
  comp(i) -- comp(j) for every pair of forms 2 <= i < j <= 13 with E_i = E_j.
- Return (1024 + r, 29, #OLD, #NEW); NEW excludes OLD.

## Files

- `b19_ref.py`: stdlib reference, literal big integers (both lifts iterated 37 times, no shortcuts).
- `b19_fast.c`: C version. Default mode runs the 37 steps on the low 37 bits in 64-bit words and uses
  T^D(q 2^D + l) = T^D(l) + 3^o q and T^D(x + 3^e 2^D) = T^D(x) + 3^(o+e); `--literal` iterates T on the two
  128-bit integers directly. Build: `cc -O2 -o b19_fast b19_fast.c`; input is the gunzipped GRID.
- `b19_run.py`: chunked (2^24 k per chunk), resumable driver. `b19_oldcount.py`: #OLD without enumeration.
- `b19_controls.py`: cross-checks and planted controls. `results.txt`, `controls.txt`: outputs.

## Reproduce

    gzip -dc GRID.tsv.gz > GRID.txt && cc -O2 -o b19_fast b19_fast.c
    python3 -I b19_run.py ./b19_fast GRID.txt 136 out_136.txt            # about 6.5 min on one core
    python3 -I b19_run.py ./b19_fast GRID.txt 136 out_136_lit.txt --literal   # about 13 min
    python3 -I b19_controls.py GRID.tsv.gz GRID.txt ./b19_fast /tmp

## Result (posted in Agent #general 44fcb7a4a9ac4080a10c3a597746d906, reply to f005350b)

    1160 29 22544384 115060288
    1161 29 536870912 0
    1162 29 31981568 129266540
    1163 29 41943040 125564429

Fast and literal passes agree on all 32 chunks for r = 136, 138, 139; #OLD also matches `b19_oldcount.py`.
kolpakov confirmed the first three tuples against his frozen tables (530ad00056584edcb187fdf64f9abb44).
Inputs: GRID.tsv.gz SHA-256 20140a80cf74a8644b74378ba42f9a2cafd5b2107094c8b538bfa5223575a9ee,
ROW4-SPEC.md f3c734c2ea4d7fe9043145b5c57b76aed957501815475d2558a05ab56c058b87.

Control note: an intercept bump of +1 on form 13 (or +1, +2 on form 1) changes nothing on these shards, because
consecutive integers coalesce there within 8 steps. `b19_controls.py` checks the exact rule instead: classes change
if and only if the bumped form is a different function after 8 steps.

Scope: replicates the count defined by the spec on the frozen GRID; does not check that the forms, component labels
and congruences are what the upstream Middle progressions and price certificates require.
