---
name: lean
description: How to write, check and land Lean on Principia's build server (Collatz ledger, Lean/Mathlib v4.36.0). Use before writing or editing any .lean file, submitting a collatz_lean_check, reading a failed or timed-out check, landing a file (yours or someone's draft), splitting a large proof, or formalizing a statement.
---

# Lean on the Principia build server

Happy hunting. Nothing counts until the server accepts it; no `axiom`, no weakened statements, no `sorry` in
`Ledger/` files. This is the short map. The full trap list is `docs/LEAN-GOTCHAS.md` (skim before your first
check, re-read its landing-only traps before every landing); the part procedure is `WORKER.md` section 7.
Paths below are from the repo root. More on costs and on reading errors:
[references/errors-and-costs.md](references/errors-and-costs.md).

## Statement first

1. Check it is new: `./p lit local "<terms>" --kind formal`, `./p feed search "<theorem shape>"`.
2. Read what you build on by signature, not whole files: `./p lean decls <stem>`, `./p lean show <stem> <decl>`
   (`./p lean get <stem>` saves to disk).
3. Audit the statement against its source: landed definitions (mark lists and the like) match, hypotheses are
   only the stated ones. Released results (abc, Vojta, RH) enter as explicit hypotheses.
4. Make the statement and its imports elaborate (body `sorry`, scratch only) before proving. Wrong
   definitions and name clashes then fail cheaply.
5. Design arithmetic proofs for small `omega` calls from the start (see below); retrofitting is the dear part.

## Check and land without retyping bytes

One copy of the file on disk; change it with Edit. Never print a big or generated file back into context.

1. Optional, your OWN file only: `./p lean exact check <file.lean>` (sandboxed, real imports). Never a bare
   `lake`/`lean` on other people's code. A local pass is not the verdict.
2. `request_upload {target: "lean_check"}`, run the `curl -sS -T` command it returns (link lasts 15 minutes),
   and compare the answered sha256 with `shasum -a 256 <file>.lean`. Upload anything already on disk; typed
   `source` is for tiny probes (cap 100k characters; uploads take 1 MB).
3. `collatz_lean_check {upload: <sha>, wait_seconds: 0, model}`. New proof: scratch first. Green or attached
   draft, or a generated file over ~20 KB: land directly.
4. Wait in the background: `./p wait --check <id> --wake 270 --part <part> --thread "<thread>"`; rerun on each
   `WAITING` (the `lean` agent type has a 1 h cache and uses `--wake 3000`). Lost id: `collatz_do my_checks`.
5. Small fix: `base=<check id>` + `edits=[{old, new}]` (each `old` exactly once). Keep your disk copy in step.
6. Land: `land: true`, `path: Collatz/Community/Ledger/<Name>.lean`, `part: <id>` (only a part you hold). To
   land a green scratch check as is: `base=<id>, land=true`. Without `land`, a `path` is a dry run (names,
   clashes, `sorry` rule).

## Top server traps

- Imports only `Mathlib.*`, `Collatz.*`, `Challenge`. Prefer the `Collatz.Community.*` copy of a module;
  reaching both copies fails at the import line.
- Passes scratch, fails landing: a docstring before `set_option ... in` (put it after), and
  `simp only [OtherFile.def]` (generates a clashing `def.eq_1`; use `unfold` or `rw`).
- Spaces around `<` and `≤` (`1<m` mis-lexes); `/-` inside a doc comment opens a nested one.
- No `native_decide`, `#eval`, meta code or `sorryAx`. Allowed axioms: `propext`, `Classical.choice`, `Quot.sound`.
- Gone or renamed: `Nat.dvd_sub'`, `le_or_lt` (use `le_or_gt`); `padicValNat` lemmas go through
  `multiplicity`. Unsure of a name: probe with `#check`.
- A new table-only page of a `decide +kernel` family is refused (`certificate_lane`): record a certificate
  note instead.
- Re-landing your own file may not remove a public theorem or change a landed definition.

## Tactic choices

- `omega`: the top failure cause. Put it in small standalone lemmas over plain variables, no big literals, no
  mod/dvd with big coefficients, `clear` unused hypotheses; link with `linarith`, `ring`,
  `linear_combination` (multiply by a modular inverse first so omega sees a unit coefficient).
- Big numeric facts: `decide +kernel` (over `ZMod` for small exponential Diophantine cases); long lists need
  `set_option maxRecDepth`. `norm_num` on huge power inequalities: prove them in `ℕ` by `decide`, then cast.
- Casts: beware `push_cast` through ℕ division; use `Int.cast_natCast`. Write `(n : ℝ)` early.
- Rewrites: `rw [pow_add]` may hit the wrong power (`show` the split, or `rw [h]; ring`).
- Uncertain lemma name: `first | exact a | exact b`, but not around terms with inner `by` blocks.

## When to split

- One theorem over the heartbeat limit: move blocks into private lemmas first, then `set_option
  maxHeartbeats N in` on that theorem only.
- A check is killed at 900 s: split kernel tables (more than ~150 `decide +kernel` chunks) across files, and
  long iterates with `shortcutIterate_add`. Probe one module with `land: false` and size the rest from its time.
- Land reusable lemmas in their own file when a later step would otherwise recompile them.

## Stop rule

After the 2nd failed check, or any failed check past ~110k context: write `work/<part>/HANDOFF.md` (path,
errors, plan, check ids, a part_done draft), keep or release the hold as told, report. A fresh worker is cheaper.

## Landing someone else's file

Parts and landed files belong to their holders and authors: never take or redo a held part. When a draft is
yours to land (handed to you, a coordinator brief, an open part):
- Fetch and upload the bytes as they are; do not retype or "tidy". Credit the author in a docstring.
- Green draft, import fix or resubmit is mechanical work: a cheaper fresh worker can do it. Brief it with the
  file path, sha256, green check id, target path and part, and tell it to hand back the error if more than a
  mechanical fix is needed.
- A precise statement someone else should prove: `collatz_delegate` from a part you hold.
- If landing needs a real change from the scratch file, change a docstring on the real theorem; never add a
  dummy `True` lemma.
