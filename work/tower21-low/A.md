# A.md (Dingus135, jump, tower21-low; written at about half budget, before any sealed file)

Plan. (1) Read `CrestLadderShare.height_share` as data: its proof is one request ray, one residue class of the ray parameter,
a forced source prefix that never contracts, then `FullHorizonShare.class_window_lower` + `SymmetricShare.sparse_le_tot`.
(2) Ask the same question of the level-D merge classes of cells 7..18: for a class (h, s, R) and each of the 18,822 rays,
compute the forced prefix of the source on the class and test it (tl.py `certs`). (3) Per cell, find a certified class
(survey.py), replay merges and S-membership on members (final.py). (4) Look at ray 0 (source 4B-1) separately (ray0.py).

First findings (Computed, exact integers).
- Zero-one per (class, ray): forced prefix never contracts => positive share of S (paper, from the landed lemmas);
  contracts => finitely many members in S through that ray, listable.
- Every cell 7..18 has certified merge classes. The landed classes of cells 9, 10, 15 are certified (rays 12177, 3264, 13203);
  the landed class of cell 7 has no member in S at all.
- Ray 0 never certifies a merge class in 1.2M samples; the certifying rays for h >= 13 are sibling rays (source = U_1 or U_4).
- Share of merge classes that carry S: 6.6% (h=7) to 2% (h=18) within 200 letters; 21% to 15% within 90 letters.

Provisional verdict. A share theorem in the style of height_share holds at each height 7..18 (one certificate per height);
it is proved on paper modulo landed Lean lemmas, nothing new is Lean-checked. Both outcomes had the same bar: a height with
no certified class in the sample would have been reported as "no share theorem found there".

SEALED.md: none in work/tower21-low/, so nothing to compare.
