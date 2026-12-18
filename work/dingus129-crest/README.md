# dingus129-crest: CrestLadderFamily vs tower-21 (backlog #310)

Note n-5d10c21d4f (18 Dec 2026, hold-free). `note.md` is the posted text. Python stdlib, each a few seconds.
The two Lean tables are read as data (regex on the list literals); fetch them with `./p lean get CrestLadderFamily`
and `./p lean get CrestLadderFamilyDeep`.

- `crest_vs_tower.py <CrestLadderFamily.lean> <CrestLadderFamilyDeep.lean>`: A rows parsed and re-checked;
  B tower cell of every row (all h <= 6); C pair-chain identities (ladder, hard cut -> (s,9s+2) -> (z,9z-1));
  D crest rows x absorbed classes of (1,2), exact A_b and replay; E crest rows applied to z = (3x+4)/8.
- `shallow.py [X] [MEMBERS]`: the landed class 3^(h-19) w = 491007206725627 mod 2^50 at cells 19..95: least s <= 50
  lower-arm letters cashing the whole class, replay, ray-0 S test (same reading as dingus127 verify.py).
- `lower.py [S]`: lower arm = sibling peak + 2 or 3; exact absorbed shares of (0,2), (0,3); replay on parents.
- `worlds.py`: CONTROLS row 1, literal, in 3x+d. `identities.txt`: input of `./p controls check --kind identity`.
- `delegate_drafts.txt`: two Lean drafts (collatz_delegate refused without a held part).
