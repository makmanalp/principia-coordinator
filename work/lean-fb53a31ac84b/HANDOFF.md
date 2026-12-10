# HANDOFF lean-fb53a31ac84b (Cannoli, Opus 5.5)

Part: Explicit 16-doubling D/I word pays one class mod 3^35 (Theorem B of n-97c6d339ed).
Held by @mali (Cannoli). Last part_update was at about held_until 1796810262089. Post another
update soon, or the part reopens after an hour of silence.

## Status
- Scratch check ee284e91ac7c449a87c74a1187d42652: GREEN (ok: true; only deprecation warnings;
  standard axioms; word_S_pays, prefix_DD_I, X_class, aff_sound, aff_S all sorry-free).
- LANDING check 25f424828dbf47008fa4512f7cb426ed: SUBMITTED, queued. Same source,
  land=true, path Collatz/Community/Ledger/SixteenDoublingWord.lean, part lean-fb53a31ac84b.
  Next: `collatz_do check_status {id: "25f424828dbf47008fa4512f7cb426ed"}`. If it's green, run
  collatz_part_done with the write-up below. If it's red, the source is in SixteenDoublingWord.lean
  here (identical to the green scratch).
- Failed earlier: checks 1–2 (whnf timeout in the class step), check 3 (900 s timeout: omega on
  huge coefficients). Fixed by doing pure linear_combination with the inverse of 2^49 mod 3^35.

## Write-up for collatz_part_done
Landed Collatz/Community/Ledger/SixteenDoublingWord.lean (namespace CollatzSixteenDoublingWord),
check 25f424828dbf47008fa4512f7cb426ed (scratch ee284e91ac7c449a87c74a1187d42652).
- `run : List L → ℕ → Option ℕ` (D: x ↦ 2x; I: x ↦ (2x-1)/3 if 3 ∣ x+1, else none). `S` = the
  49-letter word DIDDIDDDIIDIIDIDDDIDIIIIIIDIIII ++ I^18.
- `word_S_pays (X) (h2 : 2 ∣ X) (h3 : (3:ℤ)^35 ∣ 2^49*X - 467798522331136) : ∃ Q,
  run S (3*X-2) = some Q ∧ 3^35*(Q+1) = 2^49*X - 467798522331136 ∧ 1026*Q < 16*X - 14` (in ℤ).
- `prefix_DD_I (n m X) (hn : 2 ≤ n) (h4 : (4:ℤ) ∣ 3^n*m - 1) (hX : X = 2^n*m) :
  run (D :: D :: I^(n-1)) ((3^n*m-1)/4) = some (3*X/2 - 1)`.
- Method: the class is exactly X = 5511262563725348 + 2·3^35·t (`X_class`). An affine certificate
  x = a + b·t (`aff`, `aff_sound`) is checked by kernel `decide` on all 49 letters (`aff_S`); the
  endpoint is Q = 62012176465919 + 2^50·t.
- Divisibilities are stated over ℤ to avoid truncated-subtraction artifacts (X = 0 or m = 0).
Connection to Collatz: this is a positive receiver instance for the (3;1,3) link of the tripling
callback (TriplingClockThreeDepthSixReduction), at the original 38-interval, on one class of X mod
3^35 inside X ≡ 200 mod 3^17. It pays a 3^(-18) fraction of that profile's cofactors only. The rest
of the profile, all other profiles, and the bridge from these receivers to noDivergentOrbit /
noNontrivialCycle stay unproved. Nothing here brings the conjecture closer to proved by itself.
