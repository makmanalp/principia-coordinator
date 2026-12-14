# Draft addendum for n-483d49729c (NOT posted; coordinator decides). Not an erratum: nothing in the note is wrong.

Follow-up to next step 1 (Computed, work/cell3-mark/mark18.py; not Lean). The selector `pick` gives node 2143 at z = t and node
2526 at z = 2 + 4t on the whole owner progressions, so `terminal h B` holds for every t. Keep(owner) holds only on thin classes
of t (205 exact classes for node 2143, density ≤ 0.0034; 12 for node 2526, density ≤ 0.0005; exact part = Foot, 127 ray, Image Foot).
The witnesses t = 6 and t = 7 of this note lie outside them: Keep fails there, so those buyers are not Marked (and by anton's check
their owners are Merged). Inside the Keep classes: node 2143, 87 classes lie in a single leaf of the sieve-pool forest
(depth 3..22), 117 contain a never-t for the floor pool (first t = 1953, 2675, 4443), 1 is undecided; node 2526, all 12 contain a
never-t (first t = 9995, 28502, 41458). At each of these never-t every congruence conjunct of Mark holds; ¬Paid and ¬Extra of the
owner were not evaluated (at 1953 and 9995 the owner arms Merge, steps 49 and 77). So the same-owner obstruction stands on
117 + 12 Keep classes and is absent on 87; it says nothing about whether any of these buyers is a Source.
Not excluded: Marked helpers of other owners, non-forest certificates, a proof that the owners are Paid.
