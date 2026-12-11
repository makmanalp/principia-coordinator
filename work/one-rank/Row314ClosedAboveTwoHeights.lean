import Collatz.Community.Ledger.ThreeRow224Price
import Collatz.Community.Ledger.Row224HeightFiveCover
import Collatz.Community.Ledger.Row224HeightSixFullCover
import Collatz.Community.Ledger.Row224HeightSevenCover

/-! # Complete closure of Row 314, Row 303, and Row 224 heights ≥ 5 at one rank

Uses `ThreeRow224Price.W` with a 5-level grade ladder on `Live` (open row 224 ∪ open row 314):
* `grade 0`: row 224 heights 3 and 4 (`b % 288 = 244 ∧ b % 128 ≠ 20`)
* `grade 1`: row 314 off `ownTwoFive` (`ownOne`, `ownThree`, `ownFour`, `ownTwoSix`, `ownFive`)
* `grade 2`: row 314 `ownTwoFive` (`b % 2304 = 2098`, uniformly covering the old special class)
* `grade 3`: row 224 height 5 (`1684 + 2304 * t`, paid by `Row224HeightFiveCover.pay`)
* `grade 4`: row 224 heights 6 and 7 (`2836 + 4608 * t` and `532 + 9216 * t`, paid by
  `Row224HeightSixFullCover.pay` and `Row224HeightSevenCover.pay`)
* Outside `Live`: `L^4 * ThreeRow303Closed.weight b`, automatically preserving 100% of row 303
  (`ThreeRow303Closed`), row 224 heights ≥ 8, row 314 closed guards, and off-bottom induction.

All 6 uniform open row-314 classes are verified at period 1 (456 gates total, zero splitting,
`maxRat < 2^31`), reducing `NoNontrivialCycle ∧ NoDivergentOrbit` and `∀ n > 0, ReachesOne n`
strictly to **only two heights of one row**: row 224 height 3 (`244 + 576 * t`) and row 224
height 4 (`1108 + 1152 * t`).
-/

namespace CollatzConjecture.Row314ClosedAboveTwoHeights

open ThreeLowPairRank (Q)
open ThreeCompanionSevenRank (Cheap7)
open ThreeRow224Price (Live live_of_cheap)
open ThreeHeightSixGateCertificates (Form Gate value upper endpoint Avoids Safe safe_at connects)
open LowRowAffineCover (Buy Low)
open private endpoints_labels mod_val avoids_at from
  Collatz.Community.Ledger.ThreeHeightSixGateCertificates
open private invariant from Collatz.Community.Ledger.ThreeRow303Closed

set_option maxRecDepth 60000
set_option maxHeartbeats 12000000

/-- 5-level grade ladder on `Live`:
0 = row 224 h3–4; 1 = row 314 off `ownTwoFive`; 2 = row 314 `ownTwoFive`;
3 = row 224 h5; 4 = row 224 h6–7. -/
def grade (b : ℕ) : ℕ :=
  if b % 288 = 244 then
    if b % 128 ≠ 20 then 0
    else if b % 256 ≠ 20 then 3
    else 4
  else if b % 2304 = 2098 then 2
  else 1

noncomputable abbrev weight (L : ℕ) := ThreeRow224Price.W (fun b => L ^ grade b) (L ^ 4)

theorem grade_le (b : ℕ) : grade b ≤ 4 := by
  unfold grade
  split_ifs <;> decide

theorem cheaper {L cap b c : ℕ} (margin : cap < L) (bp : 0 < b) (bl : Live b) (cl : Live c)
    (g : grade c < grade b) (bound : c ≤ cap * b) : weight L c < weight L b := by
  have lp : 0 < L := by omega
  rw [weight, ThreeRow224Price.at_live cl, ThreeRow224Price.at_live bl]
  calc L ^ grade c * c ≤ L ^ grade c * (cap * b) := Nat.mul_le_mul_left _ bound
    _ < L ^ grade c * (L * b) := Nat.mul_lt_mul_of_pos_left
      (Nat.mul_lt_mul_of_pos_right margin bp) (Nat.pow_pos lp)
    _ = L ^ (grade c + 1) * b := by rw [Nat.pow_succ, Nat.mul_assoc]
    _ ≤ L ^ grade b * b := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right lp g)

private theorem live224 {b : ℕ} (row : b % 288 = 244) (lo : b % 1024 ≠ 20) : Live b :=
  live_of_cheap (Or.inl ⟨row, by omega⟩) (Or.inl row)

private theorem buyer224 {L cap b : ℕ} {deny : List (ℕ × ℕ)} {P : ℕ → Prop}
    (margin : cap < L) (bp : 0 < b) (live : Live b)
    (lower : ∀ c, Cheap7 c → Low deny c → grade c < grade b)
    (below : TriplingAgreementBelowWith (weight L) P b) : Buy cap deny P b := by
  intro c cheap low pos unit size
  have rows := low.elim (fun r => Or.inl r.1) Or.inr
  exact below c pos unit (cheaper margin bp live (live_of_cheap cheap rows)
    (lower c cheap low) size)

private def ValidGate314 (allow314 : Bool) (cap : ℕ) (source : Form) (g : Gate) : Prop :=
  0 < g.form.constant ∧ 2 ^ g.clocks ∣ g.form.slope ∧ Safe g.form ∧
  g.form.slope % 288 = 0 ∧
  ((g.form.constant % 288 = 244 ∧ Avoids g.form.constant g.form.slope 128 20) ∨
   (allow314 = true ∧ g.form.constant % 288 = 82 ∧ Avoids g.form.constant g.form.slope 2304 2098)) ∧
  g.form.constant ≤ cap * source.constant ∧ g.form.slope ≤ cap * source.slope

private instance (allow314 : Bool) (cap : ℕ) (source : Form) (g : Gate) :
    Decidable (ValidGate314 allow314 cap source g) := by
  unfold ValidGate314
  infer_instance

private def CertValid314 (allow314 : Bool) (cap : ℕ) (source : Form) (clocks : ℕ)
    (gs : List Gate) : Prop :=
  0 < source.constant ∧ 2 ^ clocks ∣ source.slope ∧
  gs.all (fun g => decide (ValidGate314 allow314 cap source g)) = true ∧
  connects (endpoint source clocks) gs (endpoint (upper source) clocks) = true

private instance (allow314 : Bool) (cap : ℕ) (source : Form) (clocks : ℕ) (gs : List Gate) :
    Decidable (CertValid314 allow314 cap source clocks gs) := by
  unfold CertValid314
  infer_instance

private theorem gate314_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L cap : ℕ} {allow314 : Bool} {source : Form} {g : Gate}
    (margin : cap < L) (ok : ValidGate314 allow314 cap source g) (t : ℕ)
    (bp : 0 < value source t) (bl : Live (value source t))
    (hgrade : (if allow314 then 2 else 1) ≤ grade (value source t))
    (below : TriplingAgreementBelowWith (weight L) P (value source t)) :
    P (value g.entry t) ↔ P (value g.exit t) := by
  obtain ⟨pos, precise, safe, fixed, kind, base, slope⟩ := ok
  obtain ⟨cheap, _, unit⟩ := safe_at safe t
  have cpos : 0 < value g.form t := by unfold value; omega
  have size : value g.form t ≤ cap * value source t := calc
    value g.form t = g.form.constant + g.form.slope * t := rfl
    _ ≤ cap * source.constant + (cap * source.slope) * t :=
      Nat.add_le_add base (Nat.mul_le_mul_right t slope)
    _ = cap * value source t := by unfold value; ring
  have ⟨cl, hg⟩ : Live (value g.form t) ∧ grade (value g.form t) < grade (value source t) := by
    rcases kind with ⟨r244, av128⟩ | ⟨hallow, r82, av2304⟩
    · have hc288 := mod_val g.form t 288 244 r244 fixed
      have hc128 := avoids_at av128 t
      change value g.form t % 128 ≠ 20 at hc128
      refine ⟨live_of_cheap cheap (Or.inl hc288), ?_⟩
      have hgc : grade (value g.form t) = 0 := by simp only [grade, if_pos hc288, if_pos hc128]
      cases allow314 <;> (simp at hgrade; omega)
    · have hc288 := mod_val g.form t 288 82 r82 fixed
      have hc2304 := avoids_at av2304 t
      change value g.form t % 2304 ≠ 2098 at hc2304
      refine ⟨live_of_cheap cheap (Or.inr hc288), ?_⟩
      have hgc : grade (value g.form t) = 1 := by
        simp only [grade, if_neg (show value g.form t % 288 ≠ 244 by omega), if_neg hc2304]
      subst hallow
      simp at hgrade
      omega
  have paid : Q P (value g.form t) :=
    below _ cpos unit (cheaper margin bp bl cl hg size)
  obtain ⟨lo, hi⟩ := endpoints_labels inv (k := t) pos precise
  have forward := lo.symm.trans (paid.trans hi)
  cases h : g.backwards
  · simpa [Gate.entry, Gate.exit, h] using forward
  · simpa [Gate.entry, Gate.exit, h] using forward.symm

private theorem path314_sound {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L cap : ℕ} {allow314 : Bool} {source : Form} {gs : List Gate} {a b : Form}
    (margin : cap < L)
    (safe : gs.all (fun g => decide (ValidGate314 allow314 cap source g)) = true)
    (path : connects a gs b = true) (t : ℕ)
    (bp : 0 < value source t) (bl : Live (value source t))
    (hgrade : (if allow314 then 2 else 1) ≤ grade (value source t))
    (below : TriplingAgreementBelowWith (weight L) P (value source t)) :
    P (value a t) ↔ P (value b t) := by
  induction gs generalizing a with
  | nil =>
    rw [show a = b from of_decide_eq_true path]
  | cons g gs ih =>
    have ⟨ok, tail⟩ := Bool.and_eq_true_iff.mp safe
    have ⟨edge, rest⟩ := Bool.and_eq_true_iff.mp path
    rw [show a = g.entry from of_decide_eq_true edge]
    exact (gate314_sound inv margin (of_decide_eq_true ok) t bp bl hgrade below).trans
      (ih tail rest)

private theorem cert314_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L cap : ℕ} {allow314 : Bool} {source : Form} {clocks : ℕ} {gs : List Gate}
    (margin : cap < L) (ok : CertValid314 allow314 cap source clocks gs) (t : ℕ)
    (bl : Live (value source t))
    (hgrade : (if allow314 then 2 else 1) ≤ grade (value source t))
    (below : TriplingAgreementBelowWith (weight L) P (value source t)) :
    Q P (value source t) := by
  obtain ⟨pos, precise, safe, path⟩ := ok
  have bp : 0 < value source t := by unfold value; omega
  obtain ⟨lo, hi⟩ := endpoints_labels inv (k := t) pos precise
  exact lo.trans ((path314_sound inv margin safe path t bp bl hgrade below).trans hi.symm)

private def gatesOwnOne : List Gate := [
  ⟨⟨169300, 1179648⟩, 17, false⟩,
  ⟨⟨146275156, 1019215872⟩, 22, false⟩,
  ⟨⟨8321431348, 57982058496⟩, 31, true⟩,
  ⟨⟨877651444, 6115295232⟩, 23, false⟩,
  ⟨⟨5785300, 40310784⟩, 11, true⟩,
  ⟨⟨126964, 884736⟩, 15, false⟩,
  ⟨⟨10834228, 75497472⟩, 23, false⟩,
  ⟨⟨292524148, 2038431744⟩, 23, false⟩,
  ⟨⟨5923613908, 41278242816⟩, 21, false⟩,
  ⟨⟨1386781012, 9663676416⟩, 30, true⟩,
  ⟨⟨346681684, 2415919104⟩, 28, false⟩,
  ⟨⟨987230548, 6879707136⟩, 20, true⟩,
  ⟨⟨1386715348, 9663676416⟩, 30, false⟩,
  ⟨⟨520016212, 3623878656⟩, 27, false⟩,
  ⟨⟨3510109396, 24461180928⟩, 25, true⟩,
  ⟨⟨292509172, 2038431744⟩, 23, true⟩,
  ⟨⟨12187828, 84934656⟩, 20, false⟩,
  ⟨⟨285652, 1990656⟩, 13, true⟩,
  ⟨⟨2030932, 14155776⟩, 19, false⟩,
  ⟨⟨7018903252, 48922361856⟩, 26, false⟩,
  ⟨⟨123379156, 859963392⟩, 17, true⟩,
  ⟨⟨779877172, 5435817984⟩, 26, false⟩,
  ⟨⟨9358523092, 65229815808⟩, 28, false⟩,
  ⟨⟨173305972, 1207959552⟩, 27, true⟩,
  ⟨⟨20563156, 143327232⟩, 16, true⟩,
  ⟨⟨43326676, 301989888⟩, 25, true⟩,
  ⟨⟨693232084, 4831838208⟩, 29, false⟩,
  ⟨⟨346616308, 2415919104⟩, 28, false⟩,
  ⟨⟨173308276, 1207959552⟩, 27, true⟩,
  ⟨⟨507700, 3538944⟩, 17, false⟩,
  ⟨⟨97478452, 679477248⟩, 23, true⟩,
  ⟨⟨259942708, 1811939328⟩, 26, true⟩,
  ⟨⟨389913940, 2717908992⟩, 25, false⟩,
  ⟨⟨17349076, 120932352⟩, 11, true⟩,
  ⟨⟨389912788, 2717908992⟩, 25, false⟩,
  ⟨⟨346588372, 2415919104⟩, 28, false⟩,
  ⟨⟨5782996, 40310784⟩, 11, true⟩,
  ⟨⟨2891476, 20155392⟩, 10, false⟩,
  ⟨⟨2772685396, 19327352832⟩, 31, false⟩,
  ⟨⟨2772684244, 19327352832⟩, 31, false⟩,
  ⟨⟨9138484, 63700992⟩, 18, true⟩,
  ⟨⟨107092, 746496⟩, 10, true⟩,
  ⟨⟨676180, 4718592⟩, 19, false⟩,
  ⟨⟨2077223284, 14495514624⟩, 29, false⟩,
  ⟨⟨2336875732, 16307453952⟩, 26, false⟩,
  ⟨⟨13692628, 95551488⟩, 17, true⟩,
  ⟨⟨109540180, 764411904⟩, 20, false⟩,
  ⟨⟨4154412340, 28991029248⟩, 30, false⟩,
  ⟨⟨43275124, 301989888⟩, 25, true⟩,
  ⟨⟨4564180, 31850496⟩, 17, true⟩,
  ⟨⟨164315476, 1146617856⟩, 19, false⟩,
  ⟨⟨519317812, 3623878656⟩, 27, true⟩,
  ⟨⟨21638260, 150994944⟩, 24, true⟩,
  ⟨⟨9128692, 63700992⟩, 18, false⟩,
  ⟨⟨1557960436, 10871635968⟩, 27, false⟩,
  ⟨⟨519320116, 3623878656⟩, 27, true⟩,
  ⟨⟨2704852, 18874368⟩, 21, true⟩,
  ⟨⟨481492, 3359232⟩, 9, false⟩,
  ⟨⟨146088244, 1019215872⟩, 22, true⟩,
  ⟨⟨5410612, 37748736⟩, 22, false⟩,
  ⟨⟨259709428, 1811939328⟩, 26, false⟩,
  ⟨⟨5135860, 35831808⟩, 14, true⟩,
  ⟨⟨64927540, 452984832⟩, 24, true⟩,
  ⟨⟨963028, 6718464⟩, 10, false⟩,
  ⟨⟨41089204, 286654464⟩, 17, true⟩,
  ⟨⟨692598484, 4831838208⟩, 29, true⟩,
  ⟨⟨16232788, 113246208⟩, 22, true⟩,
  ⟨⟨1972, 13824⟩, 9, false⟩,
  ⟨⟨1437652, 10077696⟩, 9, false⟩,
  ⟨⟨2326369492, 16307453952⟩, 26, true⟩,
  ⟨⟨64621396, 452984832⟩, 24, true⟩,
  ⟨⟨2617241716, 18345885696⟩, 23, false⟩,
  ⟨⟨344657332, 2415919104⟩, 28, true⟩,
  ⟨⟨1308620980, 9172942848⟩, 22, false⟩,
  ⟨⟨30670804, 214990848⟩, 15, true⟩,
  ⟨⟨2067939892, 14495514624⟩, 29, false⟩,
  ⟨⟨5514506452, 38654705664⟩, 32, true⟩,
  ⟨⟨33087074644, 231928233984⟩, 33, true⟩,
  ⟨⟨2944394452, 20639121408⟩, 20, false⟩,
  ⟨⟨516985588, 3623878656⟩, 27, true⟩,
  ⟨⟨81788788, 573308928⟩, 18, true⟩,
  ⟨⟨218103508, 1528823808⟩, 21, true⟩,
  ⟨⟨24233716, 169869312⟩, 21, false⟩,
  ⟨⟨36350164, 254803968⟩, 20, false⟩,
  ⟨⟨6203761876, 43486543872⟩, 29, true⟩,
  ⟨⟨12407530996, 86973087744⟩, 30, true⟩,
  ⟨⟨3101883220, 21743271936⟩, 28, true⟩,
  ⟨⟨3489619060, 24461180928⟩, 25, false⟩,
  ⟨⟨2757229876, 19327352832⟩, 31, true⟩,
  ⟨⟨387735508, 2717908992⟩, 25, true⟩,
  ⟨⟨4135826260, 28991029248⟩, 30, false⟩,
  ⟨⟨436200436, 3057647616⟩, 22, true⟩,
  ⟨⟨193866868, 1358954496⟩, 24, true⟩,
  ⟨⟨129244276, 905969664⟩, 25, false⟩,
  ⟨⟨6058324, 42467328⟩, 19, true⟩,
  ⟨⟨84052, 589824⟩, 16, false⟩,
  ⟨⟨72621172, 509607936⟩, 21, true⟩,
  ⟨⟨688557268, 4831838208⟩, 29, false⟩,
  ⟨⟨1377114292, 9663676416⟩, 30, false⟩,
  ⟨⟨1742910292, 12230590464⟩, 24, true⟩,
  ⟨⟨4538836, 31850496⟩, 17, true⟩,
  ⟨⟨145244980, 1019215872⟩, 22, false⟩,
  ⟨⟨344284372, 2415919104⟩, 28, true⟩,
  ⟨⟨145245268, 1019215872⟩, 22, false⟩,
  ⟨⟨1549282420, 10871635968⟩, 27, false⟩,
  ⟨⟨1377139924, 9663676416⟩, 30, true⟩,
  ⟨⟨36311284, 254803968⟩, 20, false⟩,
  ⟨⟨6971766580, 48922361856⟩, 26, true⟩,
  ⟨⟨980404948, 6879707136⟩, 20, false⟩,
  ⟨⟨132205386484, 927712935936⟩, 35, true⟩,
  ⟨⟨6197127508, 43486543872⟩, 29, true⟩,
  ⟨⟨1032854644, 7247757312⟩, 28, true⟩,
  ⟨⟨3231316, 22674816⟩, 7, true⟩,
  ⟨⟨16138036, 113246208⟩, 22, false⟩,
  ⟨⟨172138996, 1207959552⟩, 27, false⟩,
  ⟨⟨3404116, 23887872⟩, 15, true⟩
]

private def gatesOwnThree : List Gate := [
  ⟨⟨3118420, 4718592⟩, 19, false⟩,
  ⟨⟨28739362420, 43486543872⟩, 29, false⟩,
  ⟨⟨25546099924, 38654705664⟩, 32, true⟩,
  ⟨⟨1796210164, 2717908992⟩, 25, false⟩,
  ⟨⟨96995348596, 146767085568⟩, 26, false⟩,
  ⟨⟨4041472852, 6115295232⟩, 23, true⟩,
  ⟨⟨21554522164, 32614907904⟩, 27, false⟩,
  ⟨⟨2394946900, 3623878656⟩, 27, true⟩,
  ⟨⟨336789460, 509607936⟩, 21, false⟩,
  ⟨⟨378888148, 573308928⟩, 18, true⟩,
  ⟨⟨99789364, 150994944⟩, 24, false⟩,
  ⟨⟨24248815732, 36691771392⟩, 24, false⟩,
  ⟨⟨21554502868, 32614907904⟩, 27, true⟩,
  ⟨⟨149683924, 226492416⟩, 23, false⟩,
  ⟨⟨56131444, 84934656⟩, 20, false⟩,
  ⟨⟨399156436, 603979776⟩, 26, false⟩,
  ⟨⟨11840212, 17915904⟩, 13, true⟩,
  ⟨⟨49894228, 75497472⟩, 23, false⟩,
  ⟨⟨1197461620, 1811939328⟩, 26, false⟩,
  ⟨⟨673572052, 1019215872⟩, 22, true⟩,
  ⟨⟨2020717108, 3057647616⟩, 22, false⟩,
  ⟨⟨14369543668, 21743271936⟩, 28, true⟩,
  ⟨⟨4440052, 6718464⟩, 10, true⟩,
  ⟨⟨1596615508, 2415919104⟩, 28, false⟩,
  ⟨⟨14985172, 22674816⟩, 7, true⟩,
  ⟨⟨9355060, 14155776⟩, 19, false⟩,
  ⟨⟨898085620, 1358954496⟩, 24, false⟩,
  ⟨⟨408728740564, 618475290624⟩, 36, false⟩,
  ⟨⟨25545540052, 38654705664⟩, 32, false⟩,
  ⟨⟨1973332, 2985984⟩, 12, true⟩,
  ⟨⟨399128788, 603979776⟩, 26, false⟩,
  ⟨⟨798257620, 1207959552⟩, 27, true⟩,
  ⟨⟨1197385300, 1811939328⟩, 26, false⟩,
  ⟨⟨47357524, 71663616⟩, 15, true⟩,
  ⟨⟨7015924, 10616832⟩, 17, false⟩,
  ⟨⟨3592153396, 5435817984⟩, 26, false⟩,
  ⟨⟨798255316, 1207959552⟩, 27, false⟩,
  ⟨⟨51088339252, 77309411328⟩, 33, false⟩,
  ⟨⟨6386035924, 9663676416⟩, 30, false⟩,
  ⟨⟨3592141012, 5435817984⟩, 26, false⟩,
  ⟨⟨224508628, 339738624⟩, 22, false⟩,
  ⟨⟨1796068180, 2717908992⟩, 25, false⟩,
  ⟨⟨49890772, 75497472⟩, 23, true⟩,
  ⟨⟨99780436, 150994944⟩, 24, false⟩,
  ⟨⟨43105149172, 65229815808⟩, 28, false⟩,
  ⟨⟨79914484, 120932352⟩, 11, true⟩,
  ⟨⟨449011828, 679477248⟩, 23, false⟩,
  ⟨⟨1596486484, 2415919104⟩, 28, true⟩,
  ⟨⟨149670100, 226492416⟩, 23, false⟩,
  ⟨⟨757704916, 1146617856⟩, 19, true⟩,
  ⟨⟨6385925332, 9663676416⟩, 30, false⟩,
  ⟨⟨7184166004, 10871635968⟩, 27, true⟩,
  ⟨⟨1197361108, 1811939328⟩, 26, true⟩,
  ⟨⟨12771853300, 19327352832⟩, 31, false⟩,
  ⟨⟨387945043156, 587068342272⟩, 28, false⟩,
  ⟨⟨15785524, 23887872⟩, 15, true⟩,
  ⟨⟨18707284, 28311552⟩, 20, false⟩,
  ⟨⟨2394533332, 3623878656⟩, 27, false⟩,
  ⟨⟨448974964, 679477248⟩, 23, false⟩,
  ⟨⟨51083374420, 77309411328⟩, 33, true⟩,
  ⟨⟨168365620, 254803968⟩, 20, true⟩,
  ⟨⟨18706996, 28311552⟩, 20, false⟩,
  ⟨⟨798165172, 1207959552⟩, 27, true⟩,
  ⟨⟨199541332, 301989888⟩, 25, true⟩,
  ⟨⟨14366999764, 21743271936⟩, 28, true⟩,
  ⟨⟨284113108, 429981696⟩, 16, true⟩,
  ⟨⟨12470644, 18874368⟩, 21, false⟩,
  ⟨⟨598590676, 905969664⟩, 25, false⟩,
  ⟨⟨25539869620, 38654705664⟩, 32, false⟩,
  ⟨⟨3192483700, 4831838208⟩, 29, true⟩,
  ⟨⟨47349460, 71663616⟩, 15, true⟩,
  ⟨⟨28058932, 42467328⟩, 19, false⟩,
  ⟨⟨284096692, 429981696⟩, 16, false⟩,
  ⟨⟨6658516, 10077696⟩, 9, true⟩,
  ⟨⟨99765460, 150994944⟩, 24, true⟩,
  ⟨⟨164404, 248832⟩, 10, false⟩,
  ⟨⟨149643604, 226492416⟩, 23, false⟩,
  ⟨⟨1596198196, 2415919104⟩, 28, true⟩,
  ⟨⟨3117556, 4718592⟩, 19, false⟩,
  ⟨⟨28056916, 42467328⟩, 19, false⟩,
  ⟨⟨24241175380, 36691771392⟩, 24, false⟩,
  ⟨⟨852228820, 1289945088⟩, 16, true⟩,
  ⟨⟨673365844, 1019215872⟩, 22, false⟩,
  ⟨⟨27271316692, 41278242816⟩, 21, true⟩,
  ⟨⟨25538023252, 38654705664⟩, 32, true⟩,
  ⟨⟨8080390324, 12230590464⟩, 24, false⟩,
  ⟨⟨189384148, 286654464⟩, 17, true⟩,
  ⟨⟨399032020, 603979776⟩, 26, true⟩,
  ⟨⟨51076117972, 77309411328⟩, 33, true⟩,
  ⟨⟨51076122580, 77309411328⟩, 33, false⟩,
  ⟨⟨57460637908, 86973087744⟩, 30, true⟩,
  ⟨⟨12769030900, 19327352832⟩, 31, true⟩,
  ⟨⟨612913524148, 927712935936⟩, 35, true⟩,
  ⟨⟨224455636, 339738624⟩, 22, true⟩
]

private def gatesOwnFour : List Gate := [
  ⟨⟨759124, 9437184⟩, 20, false⟩,
  ⟨⟨737868628, 9172942848⟩, 22, false⟩,
  ⟨⟨26563270132, 330225942528⟩, 24, false⟩,
  ⟨⟨24874978132, 309237645312⟩, 35, true⟩,
  ⟨⟨30744532, 382205952⟩, 19, true⟩,
  ⟨⟨92233684, 1146617856⟩, 19, false⟩,
  ⟨⟨388671796, 4831838208⟩, 29, false⟩,
  ⟨⟨327941812, 4076863488⟩, 24, false⟩,
  ⟨⟨12437496820, 154618822656⟩, 34, false⟩,
  ⟨⟨54656884, 679477248⟩, 23, false⟩,
  ⟨⟨3498041044, 43486543872⟩, 29, false⟩,
  ⟨⟨17293780, 214990848⟩, 15, true⟩,
  ⟨⟨10248148, 127401984⟩, 19, false⟩,
  ⟨⟨13664116, 169869312⟩, 21, false⟩,
  ⟨⟨48583252, 603979776⟩, 26, false⟩,
  ⟨⟨2882260, 35831808⟩, 14, true⟩,
  ⟨⟨12145492, 150994944⟩, 24, false⟩,
  ⟨⟨291491956, 3623878656⟩, 27, false⟩,
  ⟨⟨388655956, 4831838208⟩, 29, true⟩,
  ⟨⟨1080820, 13436928⟩, 11, false⟩,
  ⟨⟨3415924, 42467328⟩, 19, true⟩,
  ⟨⟨194327380, 2415919104⟩, 28, false⟩,
  ⟨⟨960724, 11943936⟩, 14, true⟩,
  ⟨⟨640468, 7962624⟩, 15, false⟩,
  ⟨⟨368909524, 4586471424⟩, 21, false⟩,
  ⟨⟨12969460, 161243136⟩, 13, false⟩,
  ⟨⟨6218317684, 77309411328⟩, 33, false⟩,
  ⟨⟨491878612, 6115295232⟩, 23, true⟩,
  ⟨⟨81970516, 1019215872⟩, 22, false⟩,
  ⟨⟨18215668, 226492416⟩, 23, true⟩,
  ⟨⟨437172436, 5435817984⟩, 26, false⟩,
  ⟨⟨3415348, 42467328⟩, 19, false⟩,
  ⟨⟨655746868, 8153726976⟩, 25, true⟩,
  ⟨⟨72860788, 905969664⟩, 25, false⟩,
  ⟨⟨14588596, 181398528⟩, 10, false⟩,
  ⟨⟨4663085428, 57982058496⟩, 31, true⟩,
  ⟨⟨6217461460, 77309411328⟩, 33, false⟩,
  ⟨⟨6994644148, 86973087744⟩, 30, true⟩,
  ⟨⟨1748661076, 21743271936⟩, 28, true⟩,
  ⟨⟨245905588, 3057647616⟩, 22, false⟩,
  ⟨⟨5763412, 71663616⟩, 15, true⟩,
  ⟨⟨284212, 3538944⟩, 17, false⟩,
  ⟨⟨163706068, 2038431744⟩, 23, false⟩,
  ⟨⟨491118292, 6115295232⟩, 23, true⟩,
  ⟨⟨72758260, 905969664⟩, 25, false⟩,
  ⟨⟨69063508, 859963392⟩, 17, true⟩,
  ⟨⟨6063220, 75497472⟩, 23, true⟩,
  ⟨⟨194023252, 2415919104⟩, 28, false⟩,
  ⟨⟨4656554452, 57982058496⟩, 31, false⟩,
  ⟨⟨2328277204, 28991029248⟩, 30, true⟩,
  ⟨⟨582067540, 7247757312⟩, 28, false⟩,
  ⟨⟨654825844, 8153726976⟩, 25, false⟩,
  ⟨⟨1164134836, 14495514624⟩, 29, true⟩,
  ⟨⟨145516852, 1811939328⟩, 26, true⟩,
  ⟨⟨145504468, 1811939328⟩, 26, false⟩,
  ⟨⟨1309540564, 16307453952⟩, 26, true⟩,
  ⟨⟨2557684, 31850496⟩, 17, false⟩,
  ⟨⟨388009972, 4831838208⟩, 29, false⟩,
  ⟨⟨436511188, 5435817984⟩, 26, true⟩,
  ⟨⟨24250708, 301989888⟩, 25, true⟩
]

private def gatesOwnTwoSix : List Gate := [
  ⟨⟨3883348, 18874368⟩, 21, false⟩,
  ⟨⟨497064052, 2415919104⟩, 28, false⟩,
  ⟨⟨88466644, 429981696⟩, 16, false⟩,
  ⟨⟨15533236, 75497472⟩, 23, true⟩,
  ⟨⟨7766740, 37748736⟩, 22, false⟩,
  ⟨⟨419403988, 2038431744⟩, 23, true⟩,
  ⟨⟨272980, 1327104⟩, 14, false⟩,
  ⟨⟨235854964, 1146617856⟩, 19, false⟩,
  ⟨⟨559063540, 2717908992⟩, 25, false⟩,
  ⟨⟨11055700, 53747712⟩, 13, true⟩,
  ⟨⟨5823604, 28311552⟩, 20, true⟩,
  ⟨⟨62114644, 301989888⟩, 25, false⟩,
  ⟨⟨46585972, 226492416⟩, 23, true⟩,
  ⟨⟨1090900, 5308416⟩, 16, false⟩,
  ⟨⟨78544756, 382205952⟩, 19, false⟩,
  ⟨⟨3770148052, 18345885696⟩, 23, false⟩,
  ⟨⟨2234159956, 10871635968⟩, 27, false⟩,
  ⟨⟨104726260, 509607936⟩, 21, true⟩,
  ⟨⟨837810388, 4076863488⟩, 24, true⟩,
  ⟨⟨1985917780, 9663676416⟩, 30, false⟩,
  ⟨⟨52362964, 254803968⟩, 20, false⟩,
  ⟨⟨248238676, 1207959552⟩, 27, false⟩,
  ⟨⟨5522644, 26873856⟩, 12, true⟩,
  ⟨⟨3878740, 18874368⟩, 21, true⟩,
  ⟨⟨29456596, 143327232⟩, 16, false⟩,
  ⟨⟨558584308, 2717908992⟩, 25, false⟩,
  ⟨⟨3972149812, 19327352832⟩, 31, false⟩,
  ⟨⟨993036340, 4831838208⟩, 29, false⟩,
  ⟨⟨11046196, 53747712⟩, 13, true⟩,
  ⟨⟨1454644, 7077888⟩, 18, true⟩,
  ⟨⟨11631412, 56623104⟩, 21, false⟩,
  ⟨⟨5652866548, 27518828544⟩, 22, false⟩,
  ⟨⟨37262548, 181398528⟩, 10, true⟩,
  ⟨⟨15508468, 75497472⟩, 23, false⟩,
  ⟨⟨837456724, 4076863488⟩, 24, false⟩,
  ⟨⟨5955247828, 28991029248⟩, 30, true⟩,
  ⟨⟨6210388, 30233088⟩, 9, true⟩,
  ⟨⟨1453780, 7077888⟩, 18, false⟩,
  ⟨⟨992449108, 4831838208⟩, 29, true⟩,
  ⟨⟨1256069332, 6115295232⟩, 23, false⟩,
  ⟨⟨15507028, 75497472⟩, 23, true⟩,
  ⟨⟨545140, 2654208⟩, 15, false⟩,
  ⟨⟨529876180, 2579890176⟩, 17, false⟩,
  ⟨⟨992397268, 4831838208⟩, 29, true⟩,
  ⟨⟨418667572, 2038431744⟩, 23, false⟩,
  ⟨⟨248099284, 1207959552⟩, 27, true⟩,
  ⟨⟨2907316, 14155776⟩, 19, false⟩,
  ⟨⟨78497524, 382205952⟩, 19, false⟩,
  ⟨⟨15505588, 75497472⟩, 23, false⟩,
  ⟨⟨744268276, 3623878656⟩, 27, false⟩,
  ⟨⟨14718196, 71663616⟩, 15, true⟩,
  ⟨⟨186067252, 905969664⟩, 25, true⟩,
  ⟨⟨46516276, 226492416⟩, 23, false⟩,
  ⟨⟨69774580, 339738624⟩, 22, true⟩,
  ⟨⟨31010932, 150994944⟩, 24, true⟩,
  ⟨⟨279098452, 1358954496⟩, 24, false⟩,
  ⟨⟨7535658196, 36691771392⟩, 24, true⟩,
  ⟨⟨1116393940, 5435817984⟩, 26, false⟩,
  ⟨⟨20095090804, 97844723712⟩, 27, true⟩,
  ⟨⟨6698363572, 32614907904⟩, 27, false⟩,
  ⟨⟨17862302548, 86973087744⟩, 30, false⟩,
  ⟨⟨627971572, 3057647616⟩, 22, true⟩,
  ⟨⟨3104596, 15116544⟩, 8, true⟩,
  ⟨⟨181684, 884736⟩, 15, false⟩,
  ⟨⟨1984475476, 9663676416⟩, 30, true⟩,
  ⟨⟨78487732, 382205952⟩, 19, false⟩,
  ⟨⟨7937919028, 38654705664⟩, 32, true⟩,
  ⟨⟨7937921620, 38654705664⟩, 32, true⟩,
  ⟨⟨93022516, 452984832⟩, 24, true⟩,
  ⟨⟨46507348, 226492416⟩, 23, false⟩,
  ⟨⟨992156788, 4831838208⟩, 29, true⟩,
  ⟨⟨93014740, 452984832⟩, 24, true⟩,
  ⟨⟨3875284, 18874368⟩, 21, false⟩,
  ⟨⟨496022356, 2415919104⟩, 28, false⟩,
  ⟨⟨1674076276, 8153726976⟩, 25, true⟩,
  ⟨⟨23251060, 113246208⟩, 22, true⟩,
  ⟨⟨371996884, 1811939328⟩, 26, false⟩,
  ⟨⟨31743735508, 154618822656⟩, 34, true⟩,
  ⟨⟨1115990740, 5435817984⟩, 26, true⟩,
  ⟨⟨6538996, 31850496⟩, 17, false⟩,
  ⟨⟨1983979828, 9663676416⟩, 30, true⟩,
  ⟨⟨495994708, 2415919104⟩, 28, false⟩,
  ⟨⟨991989460, 4831838208⟩, 29, true⟩,
  ⟨⟨69748948, 339738624⟩, 22, false⟩,
  ⟨⟨78467572, 382205952⟩, 19, true⟩,
  ⟨⟨743986900, 3623878656⟩, 27, false⟩,
  ⟨⟨371993428, 1811939328⟩, 26, true⟩,
  ⟨⟨278998228, 1358954496⟩, 24, true⟩,
  ⟨⟨52312276, 254803968⟩, 20, true⟩
]

private def gatesOwnFive : List Gate := [
  ⟨⟨5477716, 18874368⟩, 21, false⟩,
  ⟨⟨1577582164, 5435817984⟩, 26, false⟩,
  ⟨⟨6310328500, 21743271936⟩, 28, true⟩,
  ⟨⟨89746893172, 309237645312⟩, 35, false⟩,
  ⟨⟨63892075348, 220150628352⟩, 25, true⟩,
  ⟨⟨11218359124, 38654705664⟩, 32, false⟩,
  ⟨⟨12620653876, 43486543872⟩, 29, false⟩,
  ⟨⟨22436716852, 77309411328⟩, 33, false⟩,
  ⟨⟨73949140, 254803968⟩, 20, true⟩,
  ⟨⟨4108276, 14155776⟩, 19, false⟩,
  ⟨⟨350572852, 1207959552⟩, 27, false⟩,
  ⟨⟨13865428, 47775744⟩, 16, true⟩,
  ⟨⟨87642964, 301989888⟩, 25, false⟩,
  ⟨⟨1183179988, 4076863488⟩, 24, true⟩,
  ⟨⟨2103430996, 7247757312⟩, 28, false⟩,
  ⟨⟨4732718932, 16307453952⟩, 26, false⟩,
  ⟨⟨6310291924, 21743271936⟩, 28, true⟩,
  ⟨⟨7799284, 26873856⟩, 12, true⟩,
  ⟨⟨1402286932, 4831838208⟩, 29, false⟩,
  ⟨⟨6932692, 23887872⟩, 15, true⟩,
  ⟨⟨1369396, 4718592⟩, 19, false⟩,
  ⟨⟨36973684, 127401984⟩, 19, false⟩,
  ⟨⟨16827128020, 57982058496⟩, 31, false⟩,
  ⟨⟨2366314804, 8153726976⟩, 25, true⟩,
  ⟨⟨3155081428, 10871635968⟩, 27, false⟩,
  ⟨⟨21910132, 75497472⟩, 23, false⟩,
  ⟨⟨1051686388, 3623878656⟩, 27, true⟩,
  ⟨⟨10954612, 37748736⟩, 22, false⟩,
  ⟨⟨4206565684, 14495514624⟩, 29, false⟩,
  ⟨⟨2103282676, 7247757312⟩, 28, false⟩,
  ⟨⟨394364116, 1358954496⟩, 24, false⟩,
  ⟨⟨2103274612, 7247757312⟩, 28, false⟩,
  ⟨⟨89739716788, 309237645312⟩, 35, true⟩,
  ⟨⟨18485812, 63700992⟩, 18, true⟩,
  ⟨⟨3549307348, 12230590464⟩, 24, false⟩,
  ⟨⟨11217563956, 38654705664⟩, 32, true⟩,
  ⟨⟨131455828, 452984832⟩, 24, true⟩,
  ⟨⟨2738260, 9437184⟩, 20, false⟩,
  ⟨⟨110899540, 382205952⟩, 19, true⟩,
  ⟨⟨1051474132, 3623878656⟩, 27, false⟩,
  ⟨⟨9463267540, 32614907904⟩, 27, true⟩,
  ⟨⟨18482932, 63700992⟩, 18, false⟩,
  ⟨⟨2803929076, 9663676416⟩, 30, false⟩,
  ⟨⟨3154420180, 10871635968⟩, 27, true⟩,
  ⟨⟨175245652, 603979776⟩, 26, true⟩
]

private def gatesOwnTwoFive : List Gate := [
  ⟨⟨4298068, 4718592⟩, 19, false⟩,
  ⟨⟨2200610962, 2415919104⟩, 28, true⟩,
  ⟨⟨309460852, 339738624⟩, 22, false⟩,
  ⟨⟨8802440020, 9663676416⟩, 30, false⟩,
  ⟨⟨17604877780, 19327352832⟩, 31, false⟩,
  ⟨⟨52814631124, 57982058496⟩, 31, false⟩,
  ⟨⟨7427056852, 8153726976⟩, 25, false⟩,
  ⟨⟨77365108, 84934656⟩, 20, false⟩,
  ⟨⟨550151380, 603979776⟩, 26, false⟩,
  ⟨⟨16319188, 17915904⟩, 13, true⟩,
  ⟨⟨68768596, 75497472⟩, 23, false⟩,
  ⟨⟨928376020, 1019215872⟩, 22, true⟩,
  ⟨⟨206305876, 226492416⟩, 23, true⟩,
  ⟨⟨412611796, 452984832⟩, 24, false⟩,
  ⟨⟨3713506516, 4076863488⟩, 24, true⟩,
  ⟨⟨6119668, 6718464⟩, 10, false⟩,
  ⟨⟨19341172, 21233664⟩, 18, true⟩,
  ⟨⟨3300899284, 3623878656⟩, 27, false⟩,
  ⟨⟨696283444, 764411904⟩, 20, true⟩,
  ⟨⟨8159572, 8957952⟩, 12, true⟩,
  ⟨⟨550123732, 603979776⟩, 26, false⟩,
  ⟨⟨70415836372, 77309411328⟩, 33, false⟩,
  ⟨⟨1174922452, 1289945088⟩, 16, true⟩,
  ⟨⟨3223378, 3538944⟩, 17, false⟩,
  ⟨⟨825184756, 905969664⟩, 25, false⟩,
  ⟨⟨43515604, 47775744⟩, 16, true⟩,
  ⟨⟨1650371986, 1811939328⟩, 26, false⟩,
  ⟨⟨116041780, 127401984⟩, 19, true⟩,
  ⟨⟨12238804, 13436928⟩, 11, false⟩,
  ⟨⟨3713343796, 4076863488⟩, 24, true⟩,
  ⟨⟨137531188, 150994944⟩, 24, false⟩,
  ⟨⟨206296786, 226492416⟩, 23, true⟩,
  ⟨⟨1237780882, 1358954496⟩, 24, true⟩,
  ⟨⟨412593652, 452984832⟩, 24, false⟩,
  ⟨⟨550124884, 603979776⟩, 26, true⟩,
  ⟨⟨73433044, 80621568⟩, 12, false⟩,
  ⟨⟨4401013204, 4831838208⟩, 29, true⟩,
  ⟨⟨4951140724, 5435817984⟩, 26, true⟩,
  ⟨⟨68765842, 75497472⟩, 23, false⟩,
  ⟨⟨4401010900, 4831838208⟩, 29, false⟩,
  ⟨⟨464169106, 509607936⟩, 21, false⟩,
  ⟨⟨906580, 995328⟩, 12, true⟩,
  ⟨⟨16786, 18432⟩, 11, false⟩,
  ⟨⟨68754772, 75497472⟩, 23, false⟩,
  ⟨⟨550038196, 603979776⟩, 26, true⟩,
  ⟨⟨24473746, 26873856⟩, 12, false⟩,
  ⟨⟨14851026388, 16307453952⟩, 26, false⟩,
  ⟨⟨3712756564, 4076863488⟩, 24, true⟩,
  ⟨⟨77348980, 84934656⟩, 20, false⟩,
  ⟨⟨2417140, 2654208⟩, 15, false⟩,
  ⟨⟨2148562, 2359296⟩, 18, false⟩,
  ⟨⟨5438548, 5971968⟩, 13, true⟩
]

private theorem checked_ownOne :
    CertValid314 false (2 ^ 31) ⟨82, 576⟩ 6 gatesOwnOne := by
  decide +kernel

private theorem checked_ownThree :
    CertValid314 false (2 ^ 29) ⟨1522, 2304⟩ 8 gatesOwnThree := by
  decide +kernel

private theorem checked_ownFour :
    CertValid314 false (2 ^ 27) ⟨370, 4608⟩ 9 gatesOwnFour := by
  decide +kernel

private theorem checked_ownTwoSix :
    CertValid314 false (2 ^ 26) ⟨946, 4608⟩ 9 gatesOwnTwoSix := by
  decide +kernel

private theorem checked_ownFive :
    CertValid314 false (2 ^ 26) ⟨2674, 9216⟩ 10 gatesOwnFive := by
  decide +kernel

private theorem checked_ownTwoFive :
    CertValid314 true (2 ^ 26) ⟨2098, 2304⟩ 8 gatesOwnTwoFive := by
  decide +kernel

/-- Every open row-314 caller (`82 + 288 * h`) is paid at `weight L` using exclusively
row 224 heights 3–4 (for grade-1 classes) and grade-1 row-314 helpers (for `ownTwoFive`). -/
theorem row314 {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L : ℕ} (big : 2 ^ 31 < L) (h : ℕ)
    (hn : ¬ (2 ^ 6 ∣ 46 + 162 * h ∨ 2 ^ 7 ∣ 56 + 216 * h ∨
      ∃ g w : ℕ, 3 * (82 + 288 * h) = 278 + 4 ^ (g + 11) * w ∧ (3 ^ (g + 8) * w) % 32 = 19))
    (below : TriplingAgreementBelowWith (weight L) P (82 + 288 * h)) :
    Q P (82 + 288 * h) := by
  have live : Live (82 + 288 * h) := ⟨Or.inr (Or.inr ⟨h, rfl, hn⟩), Or.inr (by omega)⟩
  by_cases h1 : h % 2 = 0
  · obtain ⟨t, rfl⟩ : ∃ t, h = 2 * t := ⟨h / 2, by omega⟩
    have e : 82 + 288 * (2 * t) = value ⟨82, 576⟩ t := by unfold value; ring
    rw [e] at live below ⊢
    exact cert314_pay inv big checked_ownOne t live
      (by change 1 ≤ grade _; unfold value grade; dsimp only; split_ifs <;> omega) below
  by_cases h3 : h % 8 = 5
  · obtain ⟨t, rfl⟩ : ∃ t, h = 5 + 8 * t := ⟨h / 8, by omega⟩
    have e : 82 + 288 * (5 + 8 * t) = value ⟨1522, 2304⟩ t := by unfold value; ring
    rw [e] at live below ⊢
    exact cert314_pay inv (by change 2 ^ 29 < L; omega) checked_ownThree t live
      (by change 1 ≤ grade _; unfold value grade; dsimp only; split_ifs <;> omega) below
  by_cases h4 : h % 16 = 1
  · obtain ⟨t, rfl⟩ : ∃ t, h = 1 + 16 * t := ⟨h / 16, by omega⟩
    have e : 82 + 288 * (1 + 16 * t) = value ⟨370, 4608⟩ t := by unfold value; ring
    rw [e] at live below ⊢
    exact cert314_pay inv (by change 2 ^ 27 < L; omega) checked_ownFour t live
      (by change 1 ≤ grade _; unfold value grade; dsimp only; split_ifs <;> omega) below
  by_cases h26 : h % 16 = 3
  · obtain ⟨t, rfl⟩ : ∃ t, h = 3 + 16 * t := ⟨h / 16, by omega⟩
    have e : 82 + 288 * (3 + 16 * t) = value ⟨946, 4608⟩ t := by unfold value; ring
    rw [e] at live below ⊢
    exact cert314_pay inv (by change 2 ^ 26 < L; omega) checked_ownTwoSix t live
      (by change 1 ≤ grade _; unfold value grade; dsimp only; split_ifs <;> omega) below
  by_cases h5 : h % 32 = 9
  · obtain ⟨t, rfl⟩ : ∃ t, h = 9 + 32 * t := ⟨h / 32, by omega⟩
    have e : 82 + 288 * (9 + 32 * t) = value ⟨2674, 9216⟩ t := by unfold value; ring
    rw [e] at live below ⊢
    exact cert314_pay inv (by change 2 ^ 26 < L; omega) checked_ownFive t live
      (by change 1 ≤ grade _; unfold value grade; dsimp only; split_ifs <;> omega) below
  by_cases h25 : h % 8 = 7
  · obtain ⟨t, rfl⟩ : ∃ t, h = 7 + 8 * t := ⟨h / 8, by omega⟩
    have e : 82 + 288 * (7 + 8 * t) = value ⟨2098, 2304⟩ t := by unfold value; ring
    rw [e] at live below ⊢
    exact cert314_pay inv (by change 2 ^ 26 < L; omega) checked_ownTwoFive t live
      (by change 2 ≤ grade _; unfold value grade; dsimp only; split_ifs <;> omega) below
  exfalso
  apply hn
  by_cases h11 : h % 16 = 11
  · right; left
    obtain ⟨k, rfl⟩ : ∃ k, h = 11 + 16 * k := ⟨h / 16, by omega⟩
    exact ⟨19 + 27 * k, by ring⟩
  · left
    obtain ⟨k, rfl⟩ : ∃ k, h = 25 + 32 * k := ⟨h / 32, by omega⟩
    exact ⟨64 + 81 * k, by ring⟩

theorem five {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (big : 2 ^ 31 < L)
    (t : ℕ) (below : TriplingAgreementBelowWith (weight L) P (1684 + 2304 * t)) :
    Q P (1684 + 2304 * t) := by
  apply Row224HeightFiveCover.pay inv t
  apply buyer224 (by change 2 ^ 28 < L; omega) (by omega) (live224 (by omega) (by omega)) ?_ below
  intro c _ low
  rcases low with ⟨r, h⟩ | r
  · have hc := h (128, 20) (by decide)
    change c % 128 ≠ 20 at hc
    unfold grade
    split_ifs <;> omega
  · unfold grade
    split_ifs <;> omega

theorem six {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (big : 2 ^ 31 < L)
    (t : ℕ) (below : TriplingAgreementBelowWith (weight L) P (2836 + 4608 * t)) :
    Q P (2836 + 4608 * t) := by
  apply Row224HeightSixFullCover.pay inv t
  apply buyer224 (by omega) (by omega) (live224 (by omega) (by omega)) ?_ below
  intro c cheap low
  rcases low with ⟨r, h⟩ | r
  · have h6 := h (512, 276) (by decide)
    have h7 := h (1024, 532) (by decide)
    change c % 512 ≠ 276 at h6
    change c % 1024 ≠ 532 at h7
    have hc : c % 256 ≠ 20 := by
      rcases cheap with ⟨_, lo⟩ | ⟨bad, _⟩ | ⟨bad, _⟩ <;> omega
    unfold grade
    split_ifs <;> omega
  · unfold grade
    split_ifs <;> omega

theorem seven {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {L : ℕ} (big : 2 ^ 31 < L)
    (t : ℕ) (below : TriplingAgreementBelowWith (weight L) P (532 + 9216 * t)) :
    Q P (532 + 9216 * t) := by
  apply Row224HeightSevenCover.pay inv t
  apply buyer224 (by change 2 ^ 30 < L; omega) (by omega) (live224 (by omega) (by omega)) ?_ below
  intro c _ low
  rcases low with ⟨r, h⟩ | r
  · have hc := h (256, 20) (by decide)
    change c % 256 ≠ 20 at hc
    unfold grade
    split_ifs <;> omega
  · unfold grade
    split_ifs <;> omega

/-- Only row 224 exact heights 3 and 4 (`244 + 576 * t` and `1108 + 1152 * t`) remain! -/
def Remaining (L : ℕ) (P : ℕ → Prop) : Prop :=
  (∀ t, TriplingAgreementBelowWith (weight L) P (244 + 576 * t) → Q P (244 + 576 * t)) ∧
  (∀ t, TriplingAgreementBelowWith (weight L) P (1108 + 1152 * t) → Q P (1108 + 1152 * t))

theorem residue_agreement_iff_remaining {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {L : ℕ} (big : 2 ^ 31 < L) : (∀ n : ℕ, 0 < n → n % 9 = 1 → Q P n) ↔ Remaining L P := by
  constructor
  · intro all
    exact ⟨fun t _ => all _ (by omega) (by omega), fun t _ => all _ (by omega) (by omega)⟩
  rintro ⟨h3, h4⟩
  have lp : 0 < L := by omega
  apply (ThreeRow224Price.criterion inv (Nat.pow_pos lp)
    (fun n => Nat.pow_le_pow_right lp (grade_le n))).mpr
  intro b live below
  rcases live.1 with ⟨k, rfl, lo⟩ | ⟨i, rfl, _⟩ | ⟨h, rfl, need⟩
  · by_cases a : k % 2 = 0
    · have e : 244 + 288 * k = 244 + 576 * (k / 2) := by omega
      rw [e] at below ⊢
      exact h3 _ below
    by_cases d : k % 4 = 3
    · have e : 244 + 288 * k = 1108 + 1152 * (k / 4) := by omega
      rw [e] at below ⊢
      exact h4 _ below
    by_cases f : k % 8 = 5
    · have e : 244 + 288 * k = 1684 + 2304 * (k / 8) := by omega
      rw [e] at below ⊢
      exact five inv big _ below
    by_cases s : k % 16 = 9
    · have e : 244 + 288 * k = 2836 + 4608 * (k / 16) := by omega
      rw [e] at below ⊢
      exact six inv big _ below
    have h256 : (56 + 72 * k) % 256 ≠ 0 := fun hz => lo (Nat.dvd_of_mod_eq_zero hz)
    have e : 244 + 288 * k = 532 + 9216 * (k / 32) := by omega
    rw [e] at below ⊢
    exact seven inv big _ below
  · rcases live.2 with r | r <;> omega
  · exact row314 inv big h need below

theorem collatz_iff_remaining {L : ℕ} (big : 2 ^ 31 < L) :
    (∀ n : ℕ, 0 < n → ReachesOne n) ↔ Remaining L ReachesOne :=
  ⟨fun all => (residue_agreement_iff_remaining invariant big).mp
    (fun n pos _ => ⟨fun _ => all (9 * n - 1) (by omega), fun _ => all n pos⟩),
   fun h => EvenCoverCert.collatz_iff_low0.mpr fun k =>
    (residue_agreement_iff_remaining invariant big).mpr h (10 + 288 * k) (by omega) (by omega)⟩

theorem open_steps_iff_remaining {L : ℕ} (big : 2 ^ 31 < L) :
    (NoNontrivialCycle ∧ NoDivergentOrbit) ↔ Remaining L ReachesOne :=
  ⟨fun h => (collatz_iff_remaining big).mp (collatz_of_open_steps h.1 h.2),
   fun h => open_steps_of_collatz ((collatz_iff_remaining big).mpr h)⟩

#print axioms row314
#print axioms five
#print axioms six
#print axioms seven
#print axioms residue_agreement_iff_remaining
#print axioms collatz_iff_remaining
#print axioms open_steps_iff_remaining

end CollatzConjecture.Row314ClosedAboveTwoHeights
