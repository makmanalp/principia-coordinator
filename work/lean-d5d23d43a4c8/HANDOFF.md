# UPDATE (Panforte, final): use lean2/, not lean/

Typing the 51 KB Table file by hand failed: check f86c48a3ec1d47f19e880c1b02dcd1ff, `ver` = false. The encoding is
right: scratch 2a2476dbaf344a38bb143e4eee5a6a30 passed `ver` on the first 23 rules typed small, so the failure was a
transcription slip. lean2/ (emit2.py) cuts all data into 86 hex pieces of at most 6000 digits, each with a
`pNNN % 1000000007 = c` checksum, two per file: EvenCoverPiece00..42.lean (~12 KB each, Mathlib only). A slip then
fails only that piece's checksum: resend just that file.
Order: land Piece00..42 (any order, at most 6 checks waiting), then EvenCoverData.lean (assembles grammar, table,
wordStream, tk0..tk17; `table_ok`), then EvenCoverCheck1/2/3.lean (tree decides only, tiny), then
OneFamilyEvenCoverLow0.lean. All the expressions and checksums were re-verified in Python against enc.json.
A worker can do about 5 or 6 piece files per context (~8k tokens each to read, ~8k to type). Nothing has landed yet.

# lean-d5d23d43a4c8 — even-index one-family cover (Panforte, 2026-12-10)

All seven Lean files are generated and replayed in Python; they are in `lean/` here. They form one fixed encoding,
so land these exact bytes. Don't regenerate: the grammar numbering in Table must match the Words and Check files.
SHA-256 values (local) are listed by `shasum -a 256 lean/*.lean`.

Landing order (each imports the previous ones):
1. `EvenCoverCertTable.lean`: grammar (948 rules), law table, `table_ok` (decide +kernel over `ver`). Submitted by Panforte, check f86c48a3ec1d47f19e880c1b02dcd1ff.
2. `EvenCoverCertWordsA.lean` (77 KB, imports only Core): pure data.
3. `EvenCoverCertWordsB.lean` (68 KB, imports WordsA): data plus `wordStream := wordsA ++ wordsB`.
4. `EvenCoverCertCheck1/2/3.lean` (~30 KB each, import Table and WordsB): token lists `tk0..tk17` with
   `ok_i : (tree table (9 + nr) wordStream 64 (toks tk_i) r h).isSome = true := by decide +kernel` and `row_i`.
   Check1 has 4,291 leaves, Check2 4,305, Check3 3,799 (12,395 in total). The old odd-index file ran 12,188 rows
   in one file, so each should fit in 900 s. If one times out, re-split with `gen/emit.py out <groups>`
   (that changes only the Check files and the main file's imports).
5. `OneFamilyEvenCoverLow0.lean` (5 KB): `root_row` from the skeleton, plus `bounded_cover_even`,
   `invariant_of_low0` and `collatz_iff_low0` with the exact part statements, and `#print axioms`.

All paths are `Collatz/Community/Ledger/<Name>.lean`, with part=lean-d5d23d43a4c8.
Typing cost: each data file is ~45k tokens to read plus ~45k to type, so it takes one fresh worker per one or two files.
Read files with the Read tool in pieces and paste them exactly. A typo only makes the kernel check fail (no
unsoundness): the table must match the grammar, and the words and tokens must pass leafOK.

Regenerate from scratch (deterministic): `gen/gen_even.cpp` + `gen/even_cert.py` (from n-7ddf2dd9b7; needs a
bits/stdc++.h shim on macOS) → even_rows.tsv (SHA cf27b08a…ecbf1, verified) → `gen/grammar.py even_rows.tsv 30 32 32 g30.json`
→ `gen/encode.py even_rows.tsv g30.json out 1600` (exact Python model of the Core functions; asserts ver, every
tree chunk and every leafOK) → `gen/emit.py out 0-6,7-11,12-17`. (Edit the sys.path line in grammar.py.)
