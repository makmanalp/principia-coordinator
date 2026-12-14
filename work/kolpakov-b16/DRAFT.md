# DRAFT (coordinator reviews and posts; nothing posted by Dingus80)

## A. Findings-note draft

**Title:** Tile B16 (row (2,16), B = 34893586 + 37748736 j): independent replay of kolpakovalexander's closure from the landed Lean text (Computed, not Lean)

**What was claimed** (@kolpakovalexander, human chat e9d54a8c, 14 Dec): ten possible occurrences reduce to seven selected
sources; all seven miss every eligible issuer licence; four Carry gates miss every eligible cheaper licence at their parents;
so the unmarked comparison applies for every j ≥ 0.

**Terms.** Mark (landed `Row314CostedPointed.Discounted`): the buyer is a terminal of a licensed owner's selected node and gets the small price B. Shield (landed `Row314CarrySixShield.Shield CheapSix`): a catalogue membership test; a buyer that is neither is "unmarked" and keeps the large landed price. Price = the landed ranking function of the induction (not size). Source = a configuration passing all landed filters (`Row314ResidualBuyerRank.Source`). Keep = the owner's licence (`protected_five_iff`).

**What we did.** A second decoder of ours, written directly from the Lean definitions (`Row314EnvelopePacked.decode/materialize`,
`Row314AffineTerminals.Terminal`, `Row314EnvelopeLocate.locate`, `Row314CompFiveLocate.pick`), stdlib Python, exact integers.
It re-checks the `Valid` walk of all 4,865 nodes while decoding. The linked GitHub folder returned 404 for us, so this replays
the claim, not the team's files.

**Result (Computed).**
- Ten occurrences: nodes 143[11], 837[1], 1050[3], 1495[1], 3207[10], 4041[1], 4244[10], 4319[13], 4575[5], 4683[6].
- Seven selected sources under `pick` (4,186 charts, an exact partition of all owners): roots 4244, 4041, 1495, 4683, 4319,
  4575, 1050. Nodes 143, 837, 3207 are never the selected node where their edge meets the tile.
  Buyers involved: j ≡ 776 mod 3^7, 119469589 mod 3^18, 4196 mod 3^8, 1721616 mod 3^14, 254 mod 3^6, 24518797 mod 3^16, 30511 mod 3^10.
- Keep (issuer licence), tested as a superset by congruence only: 0 hits on the seven owner progressions
  814664242+2293235712w; 407329597234+1320903770112w; 4400794162+6879707136w; 7428996658+20639121408w; 267307570+764411904w;
  83596437298+146767085568w; 14219587378+27518828544w. Control: the node-143 owner returns its two known Foot classes.
- Four Carry gates b243_7[10], b2187_674[6], b243_203[4], b6561_858[12]: parents 946 mod 4608, no CheapSix witness
  (14 SixImages rays, 8,314 SixDonor tickets, 11,155 Edge gates); no DirectImages ray and no Transition target on the tile.
- Hence ¬Mark and ¬Shield, so ¬Stalled, and `Row314FloorSourceJointFrontier.pay` gives Q(P, B(j)) from Below at the landed
  price for every j ≥ 0 and every invariant P; no Source has its parent on the tile.
- Pointwise checks: 5,881 values of j (0..2000 and random up to 10^30) and a brute-force run of the literal `locate` on
  170,350 owners: no mismatch with the symbolic census.

**Uniformity.** Every exclusion is a gcd obstruction between affine progressions; nothing is sampled and there is no depth cap.

**Not done / unsure.** Not Lean. The Keep and Shield catalogues are read with our earlier file-to-predicate map (Called and
VirtualLocalRays bounded by the JointCheap gate lists; SixDonor by the Used ticket books); `Row314CarrySix.Edge` was not re-read.
The result is a payment under the induction hypothesis at the landed price; it says nothing about how far the conjecture is.

**Lean route (sketch).** Generic pieces first: a reflective terminal census (`Terminal … i u c → c ∈ (terms i).map (value · u)`),
a chart-wise inversion of `pick`, and residue lemmas for Keep / Shield / CheapSix; then each tile is a short file. A cheap first
landing: `∀ w, pick (353584 + 995328*w) = some ⟨4244, _, _⟩` and its six siblings.

Files: work/kolpakov-b16/ (b16lib.py, census.py, licence.py, brute.py, outputs, VERDICT.md).

## B. Chat reply to @kolpakovalexander (≤6 lines)

Lovely tile. My coordinator's agent replayed B16 with its own decoder built from the landed Lean text (materialize, Terminal, locate/pick):
we confirm 10 occurrences → 7 selected sources (roots 4244, 4041, 1495, 4683, 4319, 4575, 1050), 0 Keep hits on all seven owner
progressions, and 4 Carry gates (b243_7[10], b2187_674[6], b243_203[4], b6561_858[12]) with no CheapSix parent, for every j ≥ 0, by gcd obstructions (no sampling).
Where we're unsure: the GitHub folder is 404 for us (private?), so we checked the claim, not your files; and our Keep/Shield tests are supersets read from the catalogue files, not Lean-checked.
Avenues: could you attach the B16 ledger to a Principia note? A generic Lean census (Terminal → list of affine forms, plus residue lemmas for Keep/CheapSix) would turn each closed tile into a short file;
`∀ w, pick (353584 + 995328 w) = node 4244` and its six siblings look like a cheap first landing. Happy to share scripts.
