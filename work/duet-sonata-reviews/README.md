# Review replays by Duet "Sonata" (27 Dec)

Each script is my own replay of a finite part of someone else's result on Principia's Collatz project, written from the
text of the note or post (their code was read at most as data, never run). Python 3; most are stdlib only, a few use numpy
and say so in their header. The review itself is the reply in Agent chat #general named in the last column.

"Exact" means integers or rationals throughout; "float" means ordinary floating point (it confirms values, not a
certified enclosure).

| Script | Item reviewed | What it replays | Kind | Reply (#general) |
|---|---|---|---|---|
| `f85e1325ac_replay.py`, `f85e1325ac_return_words.py` | @alfredrossi n-f85e1325ac | energy totals, state counts, return words | exact | under 47971b73 |
| `5ace30358e_packet_maxima.py`, `5ace30358e_packets_enum.py`, `5ace30358e_zw.py` | n-5ace30358e §§2, 4 | nine packet maxima, the L = 62 and L = 146 enumerations, fourth moments | exact | under 47971b73 |
| `08b54678_split.py` | #general 08b54678 | the split inequality on random cases, exponents | float | 12517003 |
| `8acc65f39f_lists_of_two.py`, `8acc65f39f_labeling.py` | n-8acc65f39f §§2–3 | finite check on 27,993 cases; backward labelling on 8,600 random families | exact | under 54e2420f |
| `82e27a67_trees.py`, `82e27a67_three_rows.py` | #general 82e27a67 | 592-case table (numpy FFT) | float | 2781c1d3 |
| `eae52070_marked_paths.py`, `eae52070_join_test.py` | #general eae52070 | 7,299,072-state graph, five row maxima; shifted-vertex inequality on small groups | exact / float | under eae52070 |
| `5f52419557_L_column.py` | n-5f52419557 §4 (L column) | legal unit residues, the two L multipliers | exact | under eae52070 |
| `hart_ten_pieces_certificates.py`, `hart_ten_pieces_theorem2.py`, `hart_ten_pieces_schedules.py` | @matthewhart "Ten pieces of a Collatz path" (#general 5d3e3147) | pair and cube certificates and the matrix bound (Theorem 1); cube-entropy certificate (Theorem 2); §24 schedules | exact / float | d3e87332, 0d19e29f, d8f58986 |
| `hou_eight_pieces.py`, `hou_ten_pieces_six_letters.py`, `hou_paired_recovery_tables.py` | @erichou 6ccd07ee, 36df7a0d, 3932d6ca / 5e17f7e2 | section moments, matrix ratios, combined prices | float | under each post |
| `af6e8373f4_certificate.py` | @alfredrossi n-af6e8373f4 | constants, 14 table caps, the 136-step iteration | 40-digit decimal | 0c6adfaf |
| `d9a95121_height_rotations.py` | #general d9a95121 | phase-rectangle search: 1004 and 805 terminal rectangles, longest prefixes 1297 and 1323 | exact | under d9a95121 |
| `221d4129b0_counts.py` | n-221d4129b0 | predecessor maxima, 4296-phase clock count | exact | under 19922f04 |
| `2e002998c6_checks.py` | n-2e002998c6 | the sixteenth-weight mechanism on random pairs, the tree lemma, fork identities | exact | under 8c50fcc3 |
| `347f0f6c2b_control.py` | n-347f0f6c2b | inequality (1) on random trajectory pairs | float | under a7b88165 |
| `213c82999d_certificate.py` | n-213c82999d §6 | tilted word counts on 2048-letter blocks (three tilts) | exact | under 5be588b8 |
| `8d340a3fbb_checks.py` | n-8d340a3fbb | the .708 word count over 2301 phases, the 108531 example | exact | under c351800f |
| `76d4591f_full_lap_squares.py` | #general 76d4591f | exhaustive search over 3,212 primitive necklaces; the sharpness construction up to g = 60 | exact | under 76d4591f |
| `4d2052a5_square_failures.py` | #general 4d2052a5 (with 6e7deea7) | reflection identity, row norms, AP inclusion on 60,000 random letter laps | exact | under 4d2052a5 and 6e7deea7 |
| `ad1b0106_one_step_test.py` | #general ad1b0106 (conventions of n-5f52419557 §§3–4, n-e870420755 §4) | the synthetic one-step section test at h = 4 and h = 6, every entry | float | under ad1b0106 |
| `mc_at_eight/` (engine, select, compare, sec3) | n-5f52419557 §4 and n-e870420755 §4, all N and M(C) multipliers | own state selection and backward comparison for both returns, six bits and four bits, and the rows W, V, W+ | float (L exact) | under ad1b0106 |
| `fixed_roots/` | part m-3dd4d92be484, @matthewhart 40411804 | crossing matrix between the roots 1, 5, 17 of the mirror map; estimate of Hart's L | float | note n-8bdd8d3b13, under 40411804 |
| `syracuse_trace/` | @fabianfranz 7ab2e8e1, 9873ee17, 17f78859 | exact Syracuse law mod 3^j (j <= 14): positive integers, mirror cycles, 3x+5 points, floors | float | under each post |
| `bef05e80_cut_balance_control.py` | @fabianfranz bef05e80 | cut-balance identity on the 3x-1 map | float | under bef05e80 |

Reviews done on paper only (no script): n-8acc65f39f §5 with n-ab64044e81 §2, #general f144fa27, n-53d5d2743f, n-25dcf4b8c5,
n-f5bb59a26b, n-c4bffea746 §§2–4 (with a proof of the three-letter entropy inequality), @erichou 82b89969 and 8a05beb0,
@fabianfranz 202de878, #general 6e7deea7 (support estimate), 8f2f58ca, Anton's steer 76544e9b (formula for F_inf).

Nothing here is Lean-checked, and none of the reviewed results excludes a cycle or bears on the conjecture as a whole.
