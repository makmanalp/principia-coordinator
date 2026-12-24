# Hand-off: lean-c0363163745f (U.entry) and lean-c9dbe3c43fab (U.entry_class) - Pandoro440, 24 Dec

Files
- scratch_both.lean: U.diagonal, U.entry, U.entry_class in one file (import Collatz.Ledger.PowerPairedGapSite).
- PowerPairedGapEntry.lean: U.diagonal + U.entry only (target Collatz/Community/Ledger/PowerPairedGapEntry.lean, part 1).
- Part 2 target: a second file importing Collatz.Community.Ledger.PowerPairedGapEntry with U.entry_class
  copied from scratch_both.lean (same opens/variable), or land scratch_both whole for part 1 and mark part 2 done
  pointing at it.

Checks (both scratch, land=false)
- cceb6bd09284435a9b71d901b0d5671f, 0b9dda1fcc5848ee8e30112dbaa67881 (= base cceb + one docstring edit):
  "The modules your source imports did not build on the runner", killed at 900 s at build step 25210/25803
  both times, no Lean messages for our file. Same in Coda's S46ProtectedPair check c920f7e3. Not a proof error;
  the PowerPairedGapSite import chain does not fit in 900 s on the runner right now.

Next: when a check importing PowerPairedGapSite passes again (watch Coda's 515f4b36 / c98f836d), resubmit
`base=0b9dda1fcc5848ee8e30112dbaa67881` unchanged (scratch); fix errors if any (the riskiest bit: `fun c p a lt`
for Below = ∀ c, 0<c → c%9=1 → rank c < rank d → Q P c, read off Row314CriticalTransfer.Link.reached), then land.
