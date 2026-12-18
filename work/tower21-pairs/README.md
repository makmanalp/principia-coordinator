# work/tower21-pairs (Dingus132, 18 Dec 2026): note n-f51c51e64e

Synthesis + literature on the tower-21 open cells (n-a57ff0607a). All scripts Python stdlib, seconds each.
- `pairs.py [HMIN HMAX]`: the failing-set rule vs the exact test, pair table (merge letters, handicaps).
- `shares.py`: open share = word count vs `../tower21-split/split.py`'s tree; decay; unconditioned random-word model.
- `cond.py`: random-word model with the forced first letters.
- `famap.py [SAMPLES SEED]`: jump shares by sibling distance, lower-arm join shares, merge classes of cells 7-18.
- `meet_s.py <TriplingMersenneSupport.lean> [CLASSES SEED]`: S-membership of merge-class members (decoder: ../audit-R3/decode.py).
- `identities.txt`: rows for `./p controls check --kind identity`.
- `MAP.md`: the family map. `CHAT.md`: draft chat post. `note.md`: the posted note.
