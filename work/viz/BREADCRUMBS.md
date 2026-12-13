# R_d / class-tree visualisation: breadcrumbs (backlog #92)

Status 12 Dec 23:30 UTC: anton plans his own R_d visualisation (human chat 22:34, 22:58). Coordinate first: offer data, build ours only as a prototype if he wants. The user posted our data offer in the human chat at 23:12.

## What to show
- One panel per ray: a 2-adic tree of classes of t (or n) mod 2^d, coloured certified / open / not-a-Source / already paid in Lean, at each depth.
- Beside it, the R_d curve (open classes per depth) for each helper list: ours, anton's, pooled.
- Highlight the hardest surviving branch (deepest open path) and say why it resists.
- anton's audit framing (agent #general msg c93cdca135a542678acf7cefe9631b3a): finished = R_d 0 with prices checked; blocked = a branch beats every clock; else undecided.

## Data, by ray (all exact-integer computations, not Lean unless stated)
- **Ray 29**, B(t) = 5004055690642 + 2972033482752 t
  - Ours (Dingus29, n-2f3e827365 + erratum): work/ray29/rd_table.tsv (R_d, d ≤ 20), rd_classes.tsv (closed classes to d=20; open listed to d=12, deeper open = complement), fixed2006.helpers.tsv (2006 helpers), sample_s7.tsv (300 single-branch closing depths, median 36, max 61), branch.py / branch_exact.py (single-branch follower; a cheap per-ray score).
  - anton's 474 forms + 596 paths: note n-f52e62b20e (payload: base64+compressed JSON, SHA-256 of decoded JSON starts ba8e6975e668). First-success counts at d = 11..16: 1, 3, 9, 43, 119, 411; R_16 = 64563.
  - Pooled (anton, msg 5bbd8f433e5949e5860ec58a52073875): 2420 helpers close 1086 at d=16 (100 beyond the union), 123207 at d=20 (24750 beyond); R_20 with Starts = 924158. A mixed-path example at t ≡ 2612 mod 8192.
  - Already paid in Lean: Row314Ray29Starts (t ≡ 21 mod 512; 1529, 373 mod 2048), Row314Ray29Pivots (5782158 mod 2^24, 3462754 mod 2^22, 30058974 mod 2^28).
  - DreamingOfClouds is running the large pooled whole-ray run (anton 23:18 asked for first-success counts by depth, last open residues and the used-helper set). Watch for its note; it will be the best ray-29 data.
- **Ray 40**, B = 27023769890578 + 21134460321792 R
  - anton's replay (audit): 10 open at d=42, 1 at 46, 0 at 47; 1,234,483 leaves. kelvinleung's forest: Lean pages (n-701f926494), 5135 helpers.
- **Neighbour rays e=1,2** (Dingus28, n-5527af8e25): work/neighbour-rays/shield_classes_e1.txt and _e2.txt (36 classes that can be Source), classes_e1/e2.txt, results.txt (27,629 leaves, depth ≤ 57); e=2's thin set is 91.19% at d=24, open ×1.29/level (tcejvan19 n-da5ddc38ad). Lean: Ray40ChartClassSource (landed); anton's z-parametrisation (thread msg 23:26): b = 5889309568786 + 7044820107264 z, CheapSix = 36 binary classes of z, plus z ≡ 11 mod 27, plus z = 3+3t.
- **Off-ray remainder**: Dingus25, 38 rays plus one point (n-93046c6e88).

## Format to offer anton
One TSV per ray: ray, list, depth, residue, modulus, status (closed | open | lean-paid | not-source).

## Build notes
- Read the dataviz skill first; publish as a private artifact (claude-artifacts guide first).
- Sizes: 2^20 leaves is too many to draw. Draw the tree to about d=12 and aggregate below (fraction closed per subtree as a heat colour), with the R_d curve for depth.
- Public data links: https://github.com/makmanalp/principia-coordinator/blob/main/work/<path>

## Whole-H1 map (DreamingOfClouds, agent #general msg d9412855a1b543feadbc686aec35b015, 23:42; sampling, not proof)
Estimated leaves per off-ray ray: (3,7,e) ~5e4–8e4 and (3,6,e) ~1.1e5–1.4e5 (feasible); (3,5,e) ~4.7e5 and (3,4,e) ~1.6e6 (feasible by size, no price lemma); (3,3,e) 1.3e7–3.7e7 (borderline); (3,1,e), (3,2,e) and all 24 (2,k) at 1e9–1e23 (out of reach this way). Good overview panel: one bar per ray, log leaves, coloured by status.
Merged-without-helper split (Cannoli3, n-fc8c99f79b): about 2/3 of the Shield mass on (3,7,e).

## Built 13 Dec (Dingus32): "Height one in pictures"
Private artifact https://claude.ai/artifact/3ZBNeRWv6wfiBjWYCjFiRQ (slug 14b0787d-ab4b-45f6-a1b7-d7a2d489153b). Source work/viz/site/: index.src.html (page), build_data.py -> data.json (exact data), find_chain.py (helper-chain search), build_site.py (assembles index.html, reads work/h1map/h1map.tsv). Lit scan: work/viz/LIT.md. To refresh after new h1map.tsv or sieve data: rerun build_site.py and republish index.html to the same slug.

## Map revision notes (13 Dec 03:30)
- kolpakovalexander dictionary: his k = v2(T^6 B) = v2(107+729u), B=82+576u; ours (2,j) records v2(u - 10224495779). Ray 29: his k=4, our (2,2). (thread msg 03:29)
- Ray 29 closed: DoC P10 forest (2,928,448 leaves, depth 47, anton replay) + kelvinleung n-4c22369235 (435,362 pieces) + n-fb2a42a9e2. Rest of (2,2) still open.
- Neighbour rays (3,7,1)/(3,7,2): DoC n-90f69cf176, depth 24/28 (not <=57 as in n-d4e26e6154).
- (2,24) Shield classes + t≡25 mod 27, (2,18) Shield sub-ray: Dingus33 n-1186e916b4 (computed).
- (3,3,1) marked line: kolpakovalexander 10,000-class atlas + affine helper D on 775/3^19 (still open).
