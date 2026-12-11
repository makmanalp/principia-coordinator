import Collatz.Community.Ledger.Row224FourHeights
import Collatz.Community.Ledger.ThreeGradeLadder

/-! # Row 314: gate-free cells, valid at every rank

For `B = 82 + 288 h`, suppose that after `m` shortcut steps the orbits of `B` and `9B - 1` meet,
`T^m(B) = T^m(9B - 1)`, and the odd counts satisfy `o(B) = o(9B - 1) + 2`. By the affine run
lemma the same meeting holds on the whole cell `h ≡ r (mod 2^(m-5))`, so `P B ↔ P (9B - 1)`
there for every `shortcutStep`-invariant `P`, with no helper, no price and no rank.

* `meet_cell`: the generic lemma (`T^m c = T^m (9c-1)` and odd counts differing by 2 give
  `P (c + 2^m·9t) ↔ P (9(c + 2^m·9t) - 1)` for all `t`).
* `ok d r`: the decidable test of the cell `h ≡ r (mod 2^d)` at depth `m = d + 5`.
* `cellsAt d`: all 758 minimal gate-free cells of row 314 at own height 1 or 2 (classes
  `82 + 576t`, `946 + 4608t`, `2098 + 2304t`) with `m = d + 5 ≤ 22`, from an exact scan
  (cross-checked against an independent scan); each list is checked by kernel evaluation. First cell: `h ≡ 979 (mod 1024)`,
  `T^15(B) = T^15(9B-1) = 6275 + 6561k` for `B = 282034 + 294912k`.
* `q_of_gateFree`: `gateFree h = true → Q P (82 + 288 h)`.
* `residue_agreement_iff_remainingOff`, `open_steps_iff_remainingOff`: the criterion
  `Row224FourHeights.Remaining` with every gate-free cell removed from the row-314 clause.

The cells are stated on `h` and apply to any criterion with a row-314 clause; the intended
target is the remaining row-314 obligation (own heights 1 and 2) of `Row314OwnThreeFourFive`
(n-e014373283), not yet on the ledger. Data and scan: n-2c5bc935c1 (@mali, Fable 5.2 worker
Dunce4); list cross-checked by Goober12.
-/

namespace CollatzConjecture.Row314GateFreeCells

open ThreeGradeLadder (oddc affine_run)
open ThreeLowPairRank (Q)
open Row224FourHeights (weight Row314 Remaining)
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 100000

/-- Generic gate-free meeting: if `T^m c = T^m (9c - 1)` and the odd counts differ by two,
then `P x ↔ P (9x - 1)` on the whole cell `x = c + 2^m · 9t`. -/
theorem meet_cell {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {m c : ℕ}
    (hc : 1 ≤ c) (h1 : shortcutStep^[m] c = shortcutStep^[m] (9*c-1))
    (h2 : oddc m c = oddc m (9*c-1) + 2) (t : ℕ) :
    P (c + 2^m*(9*t)) ↔ P (9*(c + 2^m*(9*t)) - 1) := by
  have e : 9*(c + 2^m*(9*t)) - 1 = (9*c-1) + 2^m*(81*t) := by
    have : 2^m*(81*t) = 9*(2^m*(9*t)) := by ring
    rw [this]
    generalize 2^m*(9*t) = X
    omega
  rw [e, affine_run hp m c (9*t), affine_run hp m (9*c-1) (81*t), h1, h2,
    show (3:ℕ)^(oddc m (9*c-1) + 2)*(9*t) = 3^(oddc m (9*c-1))*(81*t) by ring]

/-- The cell `h ≡ r (mod 2^d)` of row 314 meets gate-free at depth `d + 5`. -/
def ok (d r : ℕ) : Bool :=
  (shortcutStep^[d+5] (82+288*r) == shortcutStep^[d+5] (9*(82+288*r)-1)) &&
    (oddc (d+5) (82+288*r) == oddc (d+5) (9*(82+288*r)-1) + 2)

theorem cell {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {d r : ℕ}
    (h : ok d r = true) (k : ℕ) : Q P (82 + 288*(r + 2^d*k)) := by
  simp only [ok, Bool.and_eq_true, beq_iff_eq] at h
  have e : 82 + 288*(r + 2^d*k) = (82+288*r) + 2^(d+5)*(9*k) := by ring
  show P _ ↔ P _
  rw [e]
  exact meet_cell hp (by omega) h.1 h.2 k

/-- First cell: `h ≡ 979 (mod 1024)`, met after 15 steps at `6275 + 6561 k`. -/
theorem first_cell : shortcutStep^[15] 282034 = 6275 ∧ shortcutStep^[15] 2538305 = 6275 ∧
    oddc 15 282034 = 6 ∧ oddc 15 2538305 = 4 := by decide +kernel


def c10_0 : List ℕ := [979]

def c11_0 : List ℕ := [70, 178, 1103, 1235]

def c12_0 : List ℕ := [339, 582, 591, 690, 1459, 2771, 3602, 3823, 3960, 3996]

def c13_0 : List ℕ := [247, 530, 751, 838, 963, 1615, 2803, 2936, 3411, 3471, 3762, 3795, 4499, 4531, 5042, 5455, 6594, 7004, 7068, 7750, 8146]

def c14_0 : List ℕ := [1042, 1212, 2767, 3198, 3576, 3651, 4546, 4851, 4947, 4984, 5810, 5914, 6579, 6895, 7107, 7503, 7543, 7708, 7756, 7759, 8198, 9052, 9116, 9455, 9798, 9939, 10291, 10642, 10643, 10802, 11186, 11446, 11744, 12559, 12564, 13651, 13711, 13890, 14259, 14263, 14290, 14583, 14630, 14790, 14866, 15174]

def c15_0 : List ℕ := [668, 755, 1158, 1167, 1714, 1971, 2243, 2483, 2679, 2930, 3270, 3407, 3447, 4122, 4406, 5308, 5779, 5875, 7544, 7672, 7700, 7791, 8463, 8468, 8527, 8642, 9043, 9170, 9463, 9555, 9615, 9766, 10054, 10179, 10534, 10991, 11342, 11676, 11804, 11855, 12083, 12294, 12418, 12620, 12670, 12872, 13715, 14387, 14735, 15542, 15634, 15666, 15840, 15868, 17100, 17272, 17311, 17494, 18202, 18359, 18386, 18679, 18886, 18962, 19270, 20655, 20975, 21340, 21404, 21743, 22086, 22162, 22450, 22460, 22642, 22712, 22930, 23247, 23678, 24131, 25267, 25410, 26178, 27587, 28236, 29304, 29446, 29714, 30419, 31123, 31282, 31324, 31666, 32194, 32339, 32694]

def c16_0 : List ℕ := [294, 335, 834, 851, 982, 1504, 1602, 2547, 2686, 2750, 2799, 3891, 4019, 4102, 4478, 4680, 5138, 5827, 5847, 6195, 6296, 6424, 7606, 7648, 7962, 8118, 8947, 9363, 9906, 10167, 10194, 10435, 10487, 10556, 10675, 10770, 10932, 10950, 11091, 11151, 11462, 12690, 13094, 13204, 13818, 13900, 13971, 14111, 14520, 15055, 15870, 16435, 16655, 16850, 17143, 17362, 17372, 17510, 17519, 17655, 17747, 17807, 17958, 18726, 19534, 19782, 20044, 22146, 22227, 23132, 23346, 23548, 23740, 23858, 24060, 24207, 24696, 25043, 25295, 25464, 25490, 25734, 25743, 25975, 26104, 26394, 26479, 28275, 28828, 28915, 29532, 29596, 29884, 29906, 30135, 30236, 30354, 30451, 30703, 30996, 31006, 31122, 31684, 32120, 32178, 32195, 32248, 33218, 33459, 33946, 33974, 34359, 35731, 36252, 36380, 36431, 36850, 37126, 37318, 37638, 37711, 38482, 38775, 39311, 39874, 40118, 40210, 40386, 40531, 41032, 41676, 42070, 43191, 43462, 43639, 43695, 43796, 43846, 44271, 44367, 44407, 44892, 45231, 45554, 48147, 48254, 48660, 48706, 48707, 48751, 49428, 49714, 50872, 51014, 51139, 52163, 52242, 53068, 53378, 53580]

def c16_1 : List ℕ := [53880, 54675, 54835, 55202, 55699, 55716, 55858, 56242, 56412, 58012, 58271, 58738, 58947, 59315, 59930, 60274, 61466, 61506, 61750, 61935, 62703, 62908, 63046, 63090, 63410, 63420, 63494, 63602, 63695, 63759]

def c17_0 : List ℕ := [51, 271, 568, 959, 988, 1050, 1240, 1363, 1423, 1490, 1574, 1720, 1783, 2150, 2342, 2626, 3011, 3078, 3150, 3255, 3923, 3988, 5263, 6050, 6162, 6230, 6547, 6962, 7164, 7474, 7519, 7676, 8434, 8819, 8860, 8966, 9046, 9586, 9718, 9971, 10095, 10163, 10778, 11122, 11330, 11714, 11891, 11959, 11970, 12314, 12354, 12598, 13212, 13522, 13566, 13583, 13852, 14531, 14607, 14775, 14934, 15300, 16678, 17235, 17590, 17975, 18067, 18127, 18931, 19020, 19680, 20466, 20742, 20862, 21064, 21254, 21327, 22172, 22342, 23490, 24002, 24032, 24706, 24835, 24908, 25910, 26578, 26807, 26844, 26871, 27932, 28726, 28775, 28860, 29378, 30863, 30904, 31224, 31439, 31670, 32146, 32211, 32879, 33263, 33330, 33903, 34174, 34614, 34630, 34748, 34930, 35420, 36684, 36746, 36990, 36994, 37196, 37698, 38211, 38611, 39491, 39516, 39574, 39695, 39928, 40006, 40591, 40850, 41080, 41427, 41874, 41895, 42118, 42127, 42438, 42563, 44239, 44888, 45299, 45391, 45431, 45551, 45908, 46164, 46319, 46322, 46366, 46524, 46706, 46835, 47036, 47110, 47218, 47311, 47390, 47410, 47612, 47775, 48326, 48540]

def c17_1 : List ℕ := [48562, 48579, 48819, 48947, 49866, 49986, 50134, 50344, 50452, 50556, 50754, 51814, 51838, 52115, 52636, 52764, 52815, 52926, 53171, 53402, 53842, 54135, 54226, 54290, 54519, 54624, 54775, 54866, 55159, 55180, 55430, 55448, 55576, 55891, 56502, 56847, 58060, 58099, 58246, 59058, 59156, 60102, 60180, 60243, 60303, 60614, 60655, 60732, 60914, 61190, 61532, 61856, 61938, 62356, 63052, 64134, 64638, 65090, 66002, 66046, 66295, 66514, 66662, 66807, 67218, 68626, 70095, 70264, 70908, 71372, 72160, 72183, 72242, 72626, 72892, 73631, 73736, 74188, 74447, 74616, 74658, 74803, 75256, 75546, 77132, 78684, 79287, 79506, 80076, 80082, 80274, 80503, 80864, 82255, 82611, 83576, 84179, 84367, 84719, 85266, 85286, 85524, 85615, 85811, 86022, 86470, 86972, 87539, 88028, 88115, 88858, 89336, 89683, 89882, 90050, 90287, 90679, 91095, 91331, 92087, 92690, 92791, 92852, 93519, 93559, 93990, 94610, 94867, 95014, 95358, 97812, 97903, 98383, 98580, 100274, 100291, 100550, 100892, 100915, 101702, 101964, 102590, 103042, 103091, 103827, 103987, 104066, 104264, 104630, 104868, 105330, 105459, 105504, 105564, 106522, 107423, 107506, 107895, 109596, 109944]

def c17_2 : List ℕ := [110163, 110518, 110748, 110866, 111599, 111804, 112198, 112562, 112623, 112916, 112919, 113175, 113872, 113907, 114040, 114104, 114168, 114556, 115138, 115240, 115866, 115887, 116192, 117438, 117827, 117938, 119514, 120358, 120370, 120515, 120535, 120771, 120851, 121231, 121800, 121934, 122130, 122136, 122294, 122806, 122807, 122952, 123990, 124051, 124307, 124719, 125123, 125244, 125363, 125382, 125434, 125615, 125727, 125766, 126258, 126460, 126812, 126998, 127151, 127903, 127923, 128506, 128659, 128799, 129263, 129410, 129746, 130067, 130558, 130627]


/-- Minimal gate-free cells `h ≡ r (mod 2^d)` of row 314 at own heights 1 and 2, `d + 5 ≤ 22`. -/
def cellsAt : ℕ → List ℕ
  | 10 => c10_0
  | 11 => c11_0
  | 12 => c12_0
  | 13 => c13_0
  | 14 => c14_0
  | 15 => c15_0
  | 16 => c16_0 ++ c16_1
  | 17 => c17_0 ++ c17_1 ++ c17_2
  | _ => []

private theorem c10_0_ok : c10_0.all (ok 10) = true := by decide +kernel
private theorem c11_0_ok : c11_0.all (ok 11) = true := by decide +kernel
private theorem c12_0_ok : c12_0.all (ok 12) = true := by decide +kernel
private theorem c13_0_ok : c13_0.all (ok 13) = true := by decide +kernel
private theorem c14_0_ok : c14_0.all (ok 14) = true := by decide +kernel
private theorem c15_0_ok : c15_0.all (ok 15) = true := by decide +kernel
private theorem c16_0_ok : c16_0.all (ok 16) = true := by decide +kernel
private theorem c16_1_ok : c16_1.all (ok 16) = true := by decide +kernel
private theorem c17_0_ok : c17_0.all (ok 17) = true := by decide +kernel
private theorem c17_1_ok : c17_1.all (ok 17) = true := by decide +kernel
private theorem c17_2_ok : c17_2.all (ok 17) = true := by decide +kernel

theorem cellsAt_ok (d r : ℕ) (hr : r ∈ cellsAt d) : ok d r = true := by
  have key : ∀ (L : List ℕ) d, L.all (ok d) = true → r ∈ L → ok d r = true := by
    intro L d hL hm
    exact List.all_eq_true.mp hL r hm
  unfold cellsAt at hr
  split at hr
  · exact key (c10_0) 10 (by simp only [List.all_append, c10_0_ok, Bool.and_self, Bool.and_true]) hr
  · exact key (c11_0) 11 (by simp only [List.all_append, c11_0_ok, Bool.and_self, Bool.and_true]) hr
  · exact key (c12_0) 12 (by simp only [List.all_append, c12_0_ok, Bool.and_self, Bool.and_true]) hr
  · exact key (c13_0) 13 (by simp only [List.all_append, c13_0_ok, Bool.and_self, Bool.and_true]) hr
  · exact key (c14_0) 14 (by simp only [List.all_append, c14_0_ok, Bool.and_self, Bool.and_true]) hr
  · exact key (c15_0) 15 (by simp only [List.all_append, c15_0_ok, Bool.and_self, Bool.and_true]) hr
  · exact key (c16_0 ++ c16_1) 16 (by simp only [List.all_append, c16_0_ok, c16_1_ok, Bool.and_self, Bool.and_true]) hr
  · exact key (c17_0 ++ c17_1 ++ c17_2) 17 (by simp only [List.all_append, c17_0_ok, c17_1_ok, c17_2_ok, Bool.and_self, Bool.and_true]) hr
  · simp at hr

/-- `h` lies in one of the listed gate-free cells. -/
def gateFree (h : ℕ) : Bool := (List.range 18).any fun d => (cellsAt d).contains (h % 2^d)

/-- Every gate-free cell satisfies the row-314 agreement, at every rank. -/
theorem q_of_gateFree {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {h : ℕ}
    (g : gateFree h = true) : Q P (82 + 288*h) := by
  rw [gateFree, List.any_eq_true] at g
  obtain ⟨d, -, hd⟩ := g
  have mem : h % 2^d ∈ cellsAt d := by simpa using hd
  have e : h = h % 2^d + 2^d*(h / 2^d) := (Nat.mod_add_div h (2^d)).symm
  rw [e]
  exact cell hp (cellsAt_ok d _ mem) _

/-- The row-314 clause of `Row224FourHeights.Remaining` with the gate-free cells removed. -/
def Row314Off (L : ℕ) (P : ℕ → Prop) : Prop :=
  ∀ h, gateFree h = false → ¬(2^6∣46+162*h ∨ 2^7∣56+216*h ∨
    ∃ g w : ℕ, 3*(82+288*h)=278+4^(g+11)*w ∧ (3^(g+8)*w)%32=19) →
    TriplingAgreementBelowWith (weight L) P (82+288*h) → Q P (82+288*h)

def RemainingOff (L : ℕ) (P : ℕ → Prop) : Prop :=
  (∀ t, TriplingAgreementBelowWith (weight L) P (244+576*t) → Q P (244+576*t)) ∧
    Row314Off L P

theorem row314_iff_off {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Row314 L P ↔ Row314Off L P := by
  constructor
  · intro all h _ need below
    exact all h need below
  · intro off h need below
    cases g : gateFree h
    · exact off h g need below
    · exact q_of_gateFree hp g

theorem remaining_iff_off {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) :
    Remaining L P ↔ RemainingOff L P := by
  constructor
  · rintro ⟨three, rest⟩
    exact ⟨three, (row314_iff_off hp L).mp rest⟩
  · rintro ⟨three, rest⟩
    exact ⟨three, (row314_iff_off hp L).mpr rest⟩

theorem residue_agreement_iff_remainingOff {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (big : 2^30<L) :
    (∀ n : ℕ, 0<n → n%9=1 → Q P n) ↔ RemainingOff L P :=
  (Row224FourHeights.residue_agreement_iff_remaining inv big).trans (remaining_iff_off inv L)

theorem open_steps_iff_remainingOff {L : ℕ} (big : 2^30<L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ RemainingOff L ReachesOne :=
  (Row224FourHeights.open_steps_iff_remaining big).trans (remaining_iff_off invariant L)

#print axioms q_of_gateFree
#print axioms residue_agreement_iff_remainingOff
#print axioms open_steps_iff_remainingOff

end CollatzConjecture.Row314GateFreeCells
