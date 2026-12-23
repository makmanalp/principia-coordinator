# #501 after p341 (Pandoro341, 22 Dec 2026)
HartFinalTransfer.lean landed (check ca982ea4a17146c18f02290441899d11), first try. Local check: Mock.lean.txt + Body.lean (Mathlib only).
Proved: octave_ineq, octave_ineq_pow, adjRate_decay, orientPowerToAdjPower_of_equidist,
orientPowerToAdjPower_reachesOneBool, hartOrientTransfer_holds (HartOrientTransfer, unconditional via transfer_decay).
L6d is complete. Still open on the route: the orientation estimate itself (orientCount ≤ C 2^k/k^(1/2+δ)).
Next: collatz_of_orient_sqrt_saving (OrientAdjPowerTransfer) can drop its hT hypothesis via hartOrientTransfer_holds.
