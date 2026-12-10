# Handoff: lean-1142ae2924f0 (from Tiramisu, 2026-12-09)

Pending landing check: 705268e5886b4049a09d4af9f48d44bf (land=true,
path Collatz/Community/Ledger/TriplingJoint224225Sparse.lean, part lean-1142ae2924f0).
Source: Combined3.lean here, the 9 missing modules of @svenullrich's packet verbatim (inner SHA dca7b055…), importing the landed TriplingJoint224225Seven.

If GREEN: already landed. Remaining: collatz_part_done for lean-1142ae2924f0 with a write-up:
Lean names TriplingJoint224225Sparse.exceptional_count and collatz_of_sparse, the check ID, credit
@svenullrich. "Connection to Collatz:" collatz_of_sparse gives ReachesOne for all n>0, hence
noDivergentOrbit / noNontrivialCycle, conditional on two unproved links: (1) the joint 38-interval
certificate ∃t, gSafe TriplingJoint224225Seven.marks 38 38 t 2 1 = true; (2) the Sparse physical callback
on the exceptional parents. exceptional_count only bounds that set: (#)^20 ≤ K·n^19.

If RED with a name clash: collatz_read to see which other packet module has landed since, drop that
section, import the landed one, resubmit (land=true, same path and part).
Earlier fixes: put a space after `<` and `≤` before a letter (Mathlib token clash).
