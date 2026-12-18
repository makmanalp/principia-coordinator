# A.md (Dingus131, jump, tower21-split) — plan, first findings, provisional verdict

Written at about $4 of $6. No SEALED.md exists in this folder, so there is no reveal step; the brief's state list was the only seed.

Plan. (1) Per open cell, walk the 50 fixed letters of the lower arm and then the free bits of the member index n
(`split.py`). (2) Ask whether the arms merge outright or the lower arm joins a cashed sibling (`merge.py`, `tri.py`).
(3) Ask which members are in S through ALL 18,822 rays, for all members (`sall.py`, `smem.py`, `rays.py`).
(4) Cells 7-18: what replaces the sibling 21 levels down.

First findings (all Computed on exact integers, nothing Lean-checked).
- Cells 35, 36: the arms merge at equal clock h+54 on the whole class (no Below). Lower arm = x_21 + 2 (+3).
- Cells 19-55 (open and landed alike): the class has no member in S. 371 rays hit a member; all sources drop inside
  their fixed letters before the fuel runs out. From 56 the family meets S through ray 13203 (source U_4), from 62
  through rays 0 and 12172 as well.
- Cell 78: 4,080 of the first 4,096 members are in S. Only CASH leaves exist to depth 18; open share 0.875, 0.602,
  0.454, 0.307, 0.245 at 4, 8, 12, 16, 20 extra bits. Never zero at finite depth (the all-odd branch).
- Open cells pair up (2a+1, 2a+2): same Y = 3^(17-a) R mod 2^50, lower arms Y+1 and Y+2.

Provisional verdict. No cell is blocked for a structural reason. 13 of the 14 open cells ask nothing of StepOnS;
cell 78 is the one real gap, and its residual is a ratio-stopping-time set on a residue class mod 3^76.
Cells 7-18 have no cashed same-cofactor sibling; the continuation is (w-1)/2^(19-h), and S-content needs a climb of 16.3 bits or more.
