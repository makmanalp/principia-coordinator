import Collatz.Community.Ledger.OneFamilyOffsetSourceBypass
import Collatz.Community.Ledger.OneFamilyPaperRequestBounds

/- Fifty-eight additional whole parent progressions are absent from
SStarAvoidOffset. Data: kolpakovalexander's frozen exact58 package
(CONTRACT 51af55e1, 183 contact certificates cc774ec9). The proof skeleton
(intersection, affine drop, X-source witness) is copied from the accepted
current38 file OneFamilyScaledOffsetParentOmission; requests are classified
through coarse congruence groups (mod 432, then the group moduli) before the
exact ray test, as in the package's evaluation plan. -/
namespace CollatzConjecture.OneFamilyAdditionalOffsetParentOmission
open TriplingOneFamilySparseRequests
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

private theorem intersection_complete (p0 pS A B t0 n0 T N g : ℕ) (u v : ℤ)
    (hg : 0 < g) (hN : 0 < N) (hT : 0 < T)
    (hs : pS = g*N) (hB : B = g*T)
    (base : p0+pS*t0=A+B*n0) (minimal : n0 < N)
    (bezout : u*(N:ℤ)+v*(T:ℤ)=1)
    (t n : ℕ) (eqn : p0+pS*t=A+B*n) :
    ∃ m : ℕ,t=t0+T*m ∧ n=n0+N*m := by
  have rel0 : (pS:ℤ)*((t:ℤ)-t0)=(B:ℤ)*((n:ℤ)-n0) := by
    have b : (p0:ℤ)+(pS:ℤ)*t0=A+(B:ℤ)*n0 := by exact_mod_cast base
    have e : (p0:ℤ)+(pS:ℤ)*t=A+(B:ℤ)*n := by exact_mod_cast eqn
    nlinarith only [b,e]
  have rel : (N:ℤ)*((t:ℤ)-t0)=(T:ℤ)*((n:ℤ)-n0) := by
    have gs : (pS:ℤ)=(g:ℤ)*N := by exact_mod_cast hs
    have gb : (B:ℤ)=(g:ℤ)*T := by exact_mod_cast hB
    rw [gs,gb,mul_assoc,mul_assoc] at rel0
    exact mul_left_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hg)) rel0
  let z : ℤ := u*((n:ℤ)-n0)+v*((t:ℤ)-t0)
  have dt : (t:ℤ)-t0=(T:ℤ)*z := by
    calc
      (t:ℤ)-t0=(u*(N:ℤ)+v*(T:ℤ))*((t:ℤ)-t0) := by rw [bezout];ring
      _=u*((N:ℤ)*((t:ℤ)-t0))+v*(T:ℤ)*((t:ℤ)-t0) := by ring
      _=u*((T:ℤ)*((n:ℤ)-n0))+v*(T:ℤ)*((t:ℤ)-t0) := by rw [rel]
      _=(T:ℤ)*z := by dsimp [z];ring
  have dn : (n:ℤ)-n0=(N:ℤ)*z := by
    have h : (T:ℤ)*((n:ℤ)-n0)=(T:ℤ)*((N:ℤ)*z) := by
      rw [←rel,dt];ring
    exact mul_left_cancel₀ (by exact_mod_cast (Nat.ne_of_gt hT)) h
  have nonneg : 0 ≤ z := by
    by_contra bad
    have zz : z ≤ -1 := by omega
    have nn : (0:ℤ)<N := by exact_mod_cast hN
    have mm : (n0:ℤ)<N := by exact_mod_cast minimal
    have prod : (N:ℤ)*z ≤ -(N:ℤ) := by nlinarith only [zz,nn]
    have pn : (0:ℤ)≤n := by omega
    linarith only [dn,mm,prod,pn]
  refine ⟨z.toNat,?_,?_⟩
  · have e : (t:ℤ)=(t0:ℤ)+(T:ℤ)*(z.toNat:ℤ) := by
      rw [Int.toNat_of_nonneg nonneg]
      linarith only [dt]
    exact_mod_cast e
  · have e : (n:ℤ)=(n0:ℤ)+(N:ℤ)*(z.toNat:ℤ) := by
      rw [Int.toNat_of_nonneg nonneg]
      linarith only [dn]
    exact_mod_cast e

private theorem drop_of_iterate (n f d x : ℕ) (hd : d ≤ f)
    (pos : 0 < shortcutStep^[d] x) (lt : shortcutStep^[d] x < n) :
    drops n f x = true := by
  induction f generalizing d x with
  | zero =>
    have : d = 0 := by omega
    subst d
    simpa [drops] using And.intro pos lt
  | succ f ih =>
    cases d with
    | zero =>
      simp only [Function.iterate_zero, id_eq] at pos lt
      simp only [drops, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inl ⟨pos, lt⟩
    | succ d =>
      simp only [Function.iterate_succ_apply] at pos lt
      simp only [drops, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inr (ih d (shortcutStep x) (by omega) pos lt)

private theorem affine_drop (A S d q : ℕ)
    (stride : S = 2^d*q)
    (endpoint_pos : 0 < shortcutStep^[d] A)
    (endpoint_lt : shortcutStep^[d] A < A)
    (slope : shortcutSlope d A*q ≤ S)
    (horizon : d ≤ Nat.size A) (m : ℕ) :
    drops (A+S*m) (Nat.size (A+S*m)) (A+S*m) = true := by
  have trace : shortcutStep^[d] (A+S*m) =
      shortcutStep^[d] A + (shortcutSlope d A*q)*m := by
    rw [stride, Nat.mul_assoc, shortcutIterate_add_pow]
    ring
  apply drop_of_iterate (A+S*m) (Nat.size (A+S*m)) d (A+S*m)
  · exact horizon.trans (Nat.size_le_size (by omega))
  · rw [trace]
    omega
  · rw [trace]
    have := Nat.mul_le_mul_right m slope
    omega



private def offsetSourceBase : ℕ := 1079428281107955455

private def families : List (ℕ × ℕ) :=
            (([8, 14, 37, 41, 44, 50, 55, 59, 62, 64, 68, 71, 77, 82, 86, 95, 98, 100, 104, 118, 122, 127, 131, 136, 143, 145, 149, 152, 158, 163, 167, 170, 179, 190, 199, 203, 206, 217, 221, 224, 230, 235] : List ℕ).map
        (fun r => (393451608463849763722 + 420239888429195722752 * r,
          102118292888294560628736)) ++
       [(15195413550432741474250, 17930235239645684170752),
        (5825805649461588285802, 19147179916555230117888),
        (19965403495397635806538, 23906980319527578894336),
        (59751576262543186667386, 60514543933804184076288),
        (83194080730146064432810, 143441881917165473366016),
        (182916444150335887113610, 286883763834330946732032),
        (17483103128172574799722, 860651291502992840196096),
        (261865568616676714607770, 860651291502992840196096),
        (559374657037464363071338, 860651291502992840196096),
        (591250630796834468263786, 860651291502992840196096),
        (504992185423600578199498, 1147535055337323786928128),
        (1142511660611002682048458, 1147535055337323786928128),
        (653118805293204264321034, 1290976937254489260294144),
        (796560687210369737687050, 1290976937254489260294144),
        (962459677775053244587114, 3442605166011971360784384),
        (3257529788449700818443370, 3442605166011971360784384)])

private def Good (x : ℕ) : Prop :=
  drops x (Nat.size x) x = true ∨ ∃ j : ℕ, x=offsetSourceBase+2^60*j

private structure FullHit where
  t0 : ℕ
  T : ℕ
  n0 : ℕ
  N : ℕ
  g : ℕ
  A : ℕ
  S : ℕ
  d : ℕ
  j : ℕ
  u : ℤ
  v : ℤ

private def hitOK (B S : ℕ) (q : RequestRay) (c : FullHit) : Bool := decide (
  0<c.g ∧ 0<c.N ∧ 0<c.T ∧
  q.parentStride=c.g*c.N ∧ S=c.g*c.T ∧
  q.parentBase+q.parentStride*c.t0=B+S*c.n0 ∧
  c.n0<c.N ∧ c.u*(c.N:ℤ)+c.v*(c.T:ℤ)=1 ∧
  c.A=q.sourceBase+q.sourceStride*c.t0 ∧ c.S=q.sourceStride*c.T ∧
  (if c.d=0 then c.A=offsetSourceBase+2^60*c.j ∧ c.S=2^60*243
   else c.S=2^c.d*(c.S/2^c.d) ∧ 0<shortcutStep^[c.d] c.A ∧
     shortcutStep^[c.d] c.A<c.A ∧
     shortcutSlope c.d c.A*(c.S/2^c.d)≤c.S ∧ c.d≤Nat.size c.A))

private theorem hit_sound (B S : ℕ) (q : RequestRay) (c : FullHit) (ok : hitOK B S q c=true)
    (t n : ℕ) (contact : parent q t=B+S*n) : Good (source q t) := by
  simp only [hitOK, decide_eq_true_eq] at ok
  obtain ⟨pg,pN,pT,slope1,slope2,base,minimal,bezout,srcBase,srcStride,tail⟩ := ok
  obtain ⟨m,tm,nm⟩ := intersection_complete q.parentBase q.parentStride
    B S c.t0 c.n0 c.T c.N c.g c.u c.v
    pg pN pT slope1 slope2 base minimal bezout t n contact
  have src : source q t=c.A+c.S*m := by
    change q.sourceBase+q.sourceStride*t=c.A+c.S*m
    rw [tm, srcBase, srcStride]
    ring
  rw [src]
  unfold Good
  by_cases hd : c.d=0
  · simp only [hd, ite_true] at tail
    obtain ⟨a,s⟩ := tail
    right
    refine ⟨c.j+243*m, ?_⟩
    rw [a,s]
    ring
  · simp only [hd, ite_false] at tail
    obtain ⟨stride,ep,elt,sl,hor⟩ := tail
    exact Or.inl (affine_drop c.A c.S c.d (c.S/2^c.d)
      stride ep elt sl hor m)

private structure Hit where
  t0 : ℕ
  n0 : ℕ
  d : ℕ
  u : ℤ
  v : ℤ

private def expand (S : ℕ) (q : RequestRay) (c : Hit) : FullHit :=
  let g := Nat.gcd q.parentStride S
  let T := S/g
  let A := q.sourceBase+q.sourceStride*c.t0
  ⟨c.t0,T,c.n0,q.parentStride/g,g,A,q.sourceStride*T,c.d,
    (A-offsetSourceBase)/2^60,c.u,c.v⟩

private def missOK (a s : ℕ) (q : RequestRay) : Bool :=
  decide (q.parentBase % Nat.gcd q.parentStride s ≠ a % Nat.gcd q.parentStride s)

private theorem miss_sound (a s : ℕ) (q : RequestRay) (ok : missOK a s q=true)
    (t n : ℕ) (contact : parent q t=a+s*n) : False := by
  simp only [missOK, decide_eq_true_eq] at ok
  have left : q.parentStride % Nat.gcd q.parentStride s=0 :=
    Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left _ _)
  have right : s % Nat.gcd q.parentStride s=0 :=
    Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right _ _)
  have e := congrArg (fun x => x % Nat.gcd q.parentStride s) contact
  change (q.parentBase+q.parentStride*t) % Nat.gcd q.parentStride s =
    (a+s*n) % Nat.gcd q.parentStride s at e
  simp only [Nat.add_mod, Nat.mul_mod, left, right, zero_mul,
    Nat.zero_mod, Nat.add_zero, Nat.mod_mod] at e
  exact ok e

/-- A coarse congruence containing the whole parent ray: a miss modulo it rules
out every contact with that ray. -/
private theorem coarse_sound (R G B S : ℕ) (q : RequestRay)
    (hB : B % G=R) (hS : S % G=0) (ok : missOK R G q=true)
    (t n : ℕ) (contact : parent q t=B+S*n) : False := by
  have e1 := Nat.div_add_mod B G
  have e2 := Nat.div_add_mod S G
  rw [hB] at e1
  rw [hS, Nat.add_zero] at e2
  apply miss_sound R G q ok t (B/G+(S/G)*n)
  rw [contact]
  calc B+S*n = (G*(B/G)+R)+(G*(S/G))*n := by rw [e1, e2]
    _ = R+G*(B/G+(S/G)*n) := by ring

private def famOK (q : RequestRay) (cs : ℕ → Option Hit) (p : ℕ × ℕ) : Bool :=
  missOK p.1 p.2 q ||
    (match cs p.1 with
     | none => false
     | some c => hitOK p.1 p.2 q (expand p.2 q c))

private def groupOK (q : RequestRay) (cs : ℕ → Option Hit)
    (g : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  missOK g.1 g.2.1 q || g.2.2.all (famOK q cs)

private def phaseOK (q : RequestRay) (cs : ℕ → Option Hit)
    (ph : ℕ × ℕ × List (ℕ × ℕ × List (ℕ × ℕ))) : Bool :=
  missOK ph.1 ph.2.1 q || ph.2.2.all (groupOK q cs)

private def plan : List (ℕ × ℕ × List (ℕ × ℕ × List (ℕ × ℕ))) := [
  (10,432,[
    (393451608463849763722,420239888429195722752,[(99149825389324844610442,102118292888294560628736),(53763917438971706553226,102118292888294560628736),(42417440451383422038922,102118292888294560628736),(61328235430697229562762,102118292888294560628736),(27288804467932376019850,102118292888294560628736),(15942327480344091505546,102118292888294560628736),(84021189405873798591370,102118292888294560628736),(49981758443108945048458,102118292888294560628736),(23506645472069614515082,102118292888294560628736),(91585507397599321600906,102118292888294560628736),(57546076434834468057994,102118292888294560628736),(80239030410011037086602,102118292888294560628736),(34853122459657899029386,102118292888294560628736),(68892553422422752572298,102118292888294560628736),(30230483686936746079114,102118292888294560628736),(64269914649701599622026,102118292888294560628736),(18884006699348461564810,102118292888294560628736),(86962868624878168650634,102118292888294560628736),(75616391637289884136330,102118292888294560628736),(41576960674525030593418,102118292888294560628736),(3755370715897415545738,102118292888294560628736),(71834232641427122631562,102118292888294560628736),(94527186616603691660170,102118292888294560628736),(60487755653838838117258,102118292888294560628736),(26448324691073984574346,102118292888294560628736),(44098400005100204929930,102118292888294560628736),(32751923017511920415626,102118292888294560628736),(66791353980276773958538,102118292888294560628736),(55444876992688489444234,102118292888294560628736),(21405446029923635901322,102118292888294560628736),(40316241009237443425162,102118292888294560628736),(6276810046472589882250,102118292888294560628736),(97048625947178865996682,102118292888294560628736),(63009194984414012453770,102118292888294560628736),(28969764021649158910858,102118292888294560628736),(51662717996825727939466,102118292888294560628736),(17623287034060874396554,102118292888294560628736),(85702148959590581482378,102118292888294560628736),(70573512976139535463306,102118292888294560628736),(36534082013374681920394,102118292888294560628736),(25187605025786397406090,102118292888294560628736),(93266466951316104491914,102118292888294560628736)]),
    (122480500311159315890122,127503895037480420769792,[(1142511660611002682048458,1147535055337323786928128),(504992185423600578199498,1147535055337323786928128)]),
    (962459677775053244587114,1147535055337323786928128,[(3257529788449700818443370,3442605166011971360784384),(962459677775053244587114,3442605166011971360784384)])]),
  (154,432,[
    (15195413550432741474250,17930235239645684170752,[(15195413550432741474250,17930235239645684170752)]),
    (5825805649461588285802,19147179916555230117888,[(5825805649461588285802,19147179916555230117888)]),
    (19965403495397635806538,23906980319527578894336,[(19965403495397635806538,23906980319527578894336)]),
    (182916444150335887113610,286883763834330946732032,[(182916444150335887113610,286883763834330946732032)]),
    (79351277624542370856970,143441881917165473366016,[(796560687210369737687050,1290976937254489260294144),(653118805293204264321034,1290976937254489260294144)])]),
  (298,432,[
    (59751576262543186667386,60514543933804184076288,[(59751576262543186667386,60514543933804184076288)]),
    (83194080730146064432810,143441881917165473366016,[(83194080730146064432810,143441881917165473366016)]),
    (17483103128172574799722,31875973759370105192448,[(17483103128172574799722,860651291502992840196096),(591250630796834468263786,860651291502992840196096),(559374657037464363071338,860651291502992840196096)]),
    (261865568616676714607770,860651291502992840196096,[(261865568616676714607770,860651291502992840196096)])])]

private def coverOK : Bool :=
  families.all (fun p => plan.any (fun ph => ph.2.2.any (fun g =>
    decide (p ∈ g.2.2 ∧ p.1 % ph.2.1=ph.1 ∧ p.2 % ph.2.1=0 ∧
      p.1 % g.2.1=g.1 ∧ p.2 % g.2.1=0))))

private theorem cover_checked : coverOK=true := by decide +kernel

private theorem covers (B S : ℕ) (hf : (B,S) ∈ families) :
    ∃ ph ∈ plan, ∃ g ∈ ph.2.2, (B,S) ∈ g.2.2 ∧ B % ph.2.1=ph.1 ∧ S % ph.2.1=0 ∧
      B % g.2.1=g.1 ∧ S % g.2.1=0 := by
  have h := List.all_eq_true.mp cover_checked (B,S) hf
  obtain ⟨ph,hph,h⟩ := List.any_eq_true.mp h
  obtain ⟨g,hg,h⟩ := List.any_eq_true.mp h
  exact ⟨ph,hph,g,hg,of_decide_eq_true h⟩

private def requestOK (q : RequestRay) (cs : ℕ → Option Hit) : Bool :=
  plan.all (phaseOK q cs)

private theorem request_sound (q : RequestRay) (cs : ℕ → Option Hit)
    (ok : requestOK q cs=true) (B S : ℕ) (hf : (B,S) ∈ families) (t n : ℕ)
    (contact : parent q t=B+S*n) : Good (source q t) := by
  obtain ⟨ph,hph,g,hg,hp,r1,r2,r3,r4⟩ := covers B S hf
  have h1 : phaseOK q cs ph=true := List.all_eq_true.mp ok ph hph
  simp only [phaseOK, Bool.or_eq_true] at h1
  rcases h1 with m | h1
  · exact (coarse_sound ph.1 ph.2.1 B S q r1 r2 m t n contact).elim
  have h2 : groupOK q cs g=true := List.all_eq_true.mp h1 g hg
  simp only [groupOK, Bool.or_eq_true] at h2
  rcases h2 with m | h2
  · exact (coarse_sound g.1 g.2.1 B S q r3 r4 m t n contact).elim
  have h3 : famOK q cs (B,S)=true := List.all_eq_true.mp h2 (B,S) hp
  cases hc : cs B with
  | none =>
    simp only [famOK, hc, Bool.or_false] at h3
    exact (miss_sound B S q h3 t n contact).elim
  | some c =>
    simp only [famOK, hc, Bool.or_eq_true] at h3
    rcases h3 with m | h3
    · exact (miss_sound B S q m t n contact).elim
    · exact hit_sound B S q (expand S q c) h3 t n contact

private def listOK (cs : ℕ → ℕ → Option Hit) : ℕ → List RequestRay → Bool
  | _, [] => true
  | i, q::qs => requestOK q (cs i) && listOK cs (i+1) qs

private theorem list_sound (cs : ℕ → ℕ → Option Hit) (i : ℕ) (qs : List RequestRay)
    (ok : listOK cs i qs=true) (B S : ℕ) (hf : (B,S) ∈ families) :
    ∀ q∈qs, ∀ t n, parent q t=B+S*n → Good (source q t) := by
  induction qs generalizing i with
  | nil => simp
  | cons q qs ih =>
    simp only [listOK, Bool.and_eq_true] at ok
    intro q' mem t n contact
    rcases List.mem_cons.mp mem with eq | mem
    · subst q'
      exact request_sound q (cs i) ok.1 B S hf t n contact
    · exact ih (i+1) ok.2 q' mem t n contact

private def certData : List (ℕ × ℕ × Hit) := [
  ⟨0,3755370715897415545738,⟨26078963304843163511,0,8,1,0⟩⟩,
  ⟨0,5825805649461588285802,⟨40456983676816585317,0,10,1,0⟩⟩,
  ⟨0,6276810046472589882250,⟨43588958656059651959,0,8,1,0⟩⟩,
  ⟨0,15195413550432741474250,⟨105523705211338482459,0,8,1,0⟩⟩,
  ⟨0,15942327480344091505546,⟨110710607502389524343,0,8,1,0⟩⟩,
  ⟨0,17483103128172574799722,⟨121410438390087324997,0,10,1,0⟩⟩,
  ⟨0,17623287034060874396554,⟨122383937736533849975,0,8,1,0⟩⟩,
  ⟨0,18884006699348461564810,⟨131138935412142094199,0,8,1,0⟩⟩,
  ⟨0,19965403495397635806538,⟨138648635384705804211,0,8,1,0⟩⟩,
  ⟨0,21405446029923635901322,⟨148648930763358582647,0,8,1,0⟩⟩,
  ⟨0,23506645472069614515082,⟨163240593556038989687,0,8,1,0⟩⟩,
  ⟨0,25187605025786397406090,⟨174913923790183315319,0,8,1,0⟩⟩,
  ⟨0,26448324691073984574346,⟨183668921465791559543,0,8,1,0⟩⟩,
  ⟨0,27288804467932376019850,⟨189505586582863722359,0,8,1,0⟩⟩,
  ⟨0,28969764021649158910858,⟨201178916817008047991,0,8,1,0⟩⟩,
  ⟨0,30230483686936746079114,⟨209933914492616292215,0,8,1,0⟩⟩,
  ⟨0,32751923017511920415626,⟨227443909843832780663,0,8,1,0⟩⟩,
  ⟨0,34853122459657899029386,⟨242035572636513187703,0,8,1,0⟩⟩,
  ⟨0,36534082013374681920394,⟨253708902870657513335,0,8,1,0⟩⟩,
  ⟨0,40316241009237443425162,⟨279973895897482246007,0,8,1,0⟩⟩,
  ⟨0,41576960674525030593418,⟨288728893573090490231,0,8,1,0⟩⟩,
  ⟨0,42417440451383422038922,⟨294565558690162653047,0,8,1,0⟩⟩,
  ⟨0,44098400005100204929930,⟨306238888924306978679,0,8,1,0⟩⟩,
  ⟨0,49981758443108945048458,⟨347095544743812118391,0,8,1,0⟩⟩,
  ⟨0,51662717996825727939466,⟨358768874977956444023,0,8,1,0⟩⟩,
  ⟨0,53763917438971706553226,⟨373360537770636851063,0,8,1,0⟩⟩,
  ⟨0,55444876992688489444234,⟨385033868004781176695,0,8,1,0⟩⟩,
  ⟨0,57546076434834468057994,⟨399625530797461583735,0,8,1,0⟩⟩,
  ⟨0,59751576262543186667386,⟨414941501823216574078,0,12,1,0⟩⟩,
  ⟨0,60487755653838838117258,⟨420053858707214153591,0,8,1,0⟩⟩,
  ⟨0,61328235430697229562762,⟨425890523824286316407,0,8,1,0⟩⟩,
  ⟨0,63009194984414012453770,⟨437563854058430642039,0,8,1,0⟩⟩,
  ⟨0,64269914649701599622026,⟨446318851734038886263,0,8,1,0⟩⟩,
  ⟨0,66791353980276773958538,⟨463828847085255374711,0,8,1,0⟩⟩,
  ⟨0,68892553422422752572298,⟨478420509877935781751,0,8,1,0⟩⟩,
  ⟨0,70573512976139535463306,⟨490093840112080107383,0,8,1,0⟩⟩,
  ⟨0,71834232641427122631562,⟨498848837787688351607,0,8,1,0⟩⟩,
  ⟨0,75616391637289884136330,⟨525113830814513084279,0,8,1,0⟩⟩,
  ⟨0,80239030410011037086602,⟨557215488958409979767,0,8,1,0⟩⟩,
  ⟨0,83194080730146064432810,⟨577736671737125447449,0,16,1,0⟩⟩,
  ⟨0,84021189405873798591370,⟨583480481985234712439,0,8,1,0⟩⟩,
  ⟨0,85702148959590581482378,⟨595153812219379038071,0,8,1,0⟩⟩,
  ⟨0,86962868624878168650634,⟨603908809894987282295,0,8,1,0⟩⟩,
  ⟨0,91585507397599321600906,⟨636010468038884177783,0,8,1,0⟩⟩,
  ⟨0,93266466951316104491914,⟨647683798273028503415,0,8,1,0⟩⟩,
  ⟨0,94527186616603691660170,⟨656438795948636747639,0,8,1,0⟩⟩,
  ⟨0,97048625947178865996682,⟨673948791299853236087,0,8,1,0⟩⟩,
  ⟨0,99149825389324844610442,⟨688540454092533643127,0,8,1,0⟩⟩,
  ⟨0,182916444150335887113610,⟨1270253084377332549399,0,8,1,0⟩⟩,
  ⟨0,261865568616676714607770,⟨1818510893171366073664,0,12,1,0⟩⟩,
  ⟨0,504992185423600578199498,⟨3506890176552781793051,0,8,1,0⟩⟩,
  ⟨0,559374657037464363071338,⟨3884546229426835854661,0,10,1,0⟩⟩,
  ⟨0,591250630796834468263786,⟨4105907158311350474053,0,10,1,0⟩⟩,
  ⟨0,653118805293204264321034,⟨4535547258980585168895,0,8,1,0⟩⟩,
  ⟨0,796560687210369737687050,⟨5531671438960900956159,0,8,1,0⟩⟩,
  ⟨0,962459677775053244587114,⟨6683747762326758642965,0,10,1,0⟩⟩,
  ⟨0,1142511660611002682048458,⟨7934108754243074180891,0,8,1,0⟩⟩,
  ⟨0,3257529788449700818443370,⟨22621734642011811239189,0,10,1,0⟩⟩,
  ⟨1,19965403495397635806538,⟨270798115985753522,0,23,1,0⟩⟩,
  ⟨4,796560687210369737687050,⟨22764079995723872246,0,13,1,0⟩⟩,
  ⟨43,3755370715897415545738,⟨6366934400596474,0,18,1,0⟩⟩,
  ⟨43,6276810046472589882250,⟨10641835609389562,0,18,1,0⟩⟩,
  ⟨43,15942327480344091505546,⟨27028956909763066,0,18,1,0⟩⟩,
  ⟨43,17623287034060874396554,⟨29878891048958458,0,18,1,0⟩⟩,
  ⟨43,18884006699348461564810,⟨32016341653355002,0,18,1,0⟩⟩,
  ⟨43,21405446029923635901322,⟨36291242862148090,0,18,1,0⟩⟩,
  ⟨43,23506645472069614515082,⟨39853660536142330,0,18,1,0⟩⟩,
  ⟨43,25187605025786397406090,⟨42703594675337722,0,18,1,0⟩⟩,
  ⟨43,26448324691073984574346,⟨44841045279734266,0,18,1,0⟩⟩,
  ⟨43,27288804467932376019850,⟨46266012349331962,0,18,1,0⟩⟩,
  ⟨43,28969764021649158910858,⟨49115946488527354,0,18,1,0⟩⟩,
  ⟨43,30230483686936746079114,⟨51253397092923898,0,18,1,0⟩⟩,
  ⟨43,32751923017511920415626,⟨55528298301716986,0,18,1,0⟩⟩,
  ⟨43,34853122459657899029386,⟨59090715975711226,0,18,1,0⟩⟩,
  ⟨43,36534082013374681920394,⟨61940650114906618,0,18,1,0⟩⟩,
  ⟨43,40316241009237443425162,⟨68353001928096250,0,18,1,0⟩⟩,
  ⟨43,41576960674525030593418,⟨70490452532492794,0,18,1,0⟩⟩,
  ⟨43,42417440451383422038922,⟨71915419602090490,0,18,1,0⟩⟩,
  ⟨43,44098400005100204929930,⟨74765353741285882,0,18,1,0⟩⟩,
  ⟨43,49981758443108945048458,⟨84740123228469754,0,18,1,0⟩⟩,
  ⟨43,51662717996825727939466,⟨87590057367665146,0,18,1,0⟩⟩,
  ⟨43,53763917438971706553226,⟨91152475041659386,0,18,1,0⟩⟩,
  ⟨43,55444876992688489444234,⟨94002409180854778,0,18,1,0⟩⟩,
  ⟨43,57546076434834468057994,⟨97564826854849018,0,18,1,0⟩⟩,
  ⟨43,60487755653838838117258,⟨102552211598440954,0,18,1,0⟩⟩,
  ⟨43,61328235430697229562762,⟨103977178668038650,0,18,1,0⟩⟩,
  ⟨43,63009194984414012453770,⟨106827112807234042,0,18,1,0⟩⟩,
  ⟨43,64269914649701599622026,⟨108964563411630586,0,18,1,0⟩⟩,
  ⟨43,66791353980276773958538,⟨113239464620423674,0,18,1,0⟩⟩,
  ⟨43,68892553422422752572298,⟨116801882294417914,0,18,1,0⟩⟩,
  ⟨43,70573512976139535463306,⟨119651816433613306,0,18,1,0⟩⟩,
  ⟨43,71834232641427122631562,⟨121789267038009850,0,18,1,0⟩⟩,
  ⟨43,75616391637289884136330,⟨128201618851199482,0,18,1,0⟩⟩,
  ⟨43,80239030410011037086602,⟨136038937733986810,0,18,1,0⟩⟩,
  ⟨43,84021189405873798591370,⟨142451289547176442,0,18,1,0⟩⟩,
  ⟨43,85702148959590581482378,⟨145301223686371834,0,18,1,0⟩⟩,
  ⟨43,86962868624878168650634,⟨147438674290768378,0,18,1,0⟩⟩,
  ⟨43,91585507397599321600906,⟨155275993173555706,0,18,1,0⟩⟩,
  ⟨43,93266466951316104491914,⟨158125927312751098,0,18,1,0⟩⟩,
  ⟨43,94527186616603691660170,⟨160263377917147642,0,18,1,0⟩⟩,
  ⟨43,97048625947178865996682,⟨164538279125940730,0,18,1,0⟩⟩,
  ⟨43,99149825389324844610442,⟨168100696799934970,0,18,1,0⟩⟩,
  ⟨281,59751576262543186667386,⟨45024034486026102,0,24,1,0⟩⟩,
  ⟨1475,796560687210369737687050,⟨1583260746993653201,55,13,882483126983018673,(-31)⟩⟩,
  ⟨2842,653118805293204264321034,⟨27103464249785513803,59,15,3188326136196712625,(-7)⟩⟩,
  ⟨3169,559374657037464363071338,⟨56160035985706815117,61,16,(-33705162011222390607),37⟩⟩,
  ⟨5052,1142511660611002682048458,⟨76471974476403610382,6,35,120245442850847447571,(-11)⟩⟩,
  ⟨5058,1142511660611002682048458,⟨185786013431719471810,16,35,120245442850847447571,(-11)⟩⟩,
  ⟨5447,15195413550432741474250,⟨477085617455775,0,0,1,0⟩⟩,
  ⟨6126,19965403495397635806538,⟨470135618030821,0,0,1,0⟩⟩,
  ⟨7245,15195413550432741474250,⟨970565299737296583,306,13,(-670560655628673687),212⟩⟩,
  ⟨7245,19965403495397635806538,⟨3773844217153171723,894,13,(-223520218542891229),53⟩⟩,
  ⟨7307,59751576262543186667386,⟨555852277605259,0,0,1,0⟩⟩,
  ⟨7355,504992185423600578199498,⟨1981885091458231,0,23,1,0⟩⟩,
  ⟨7376,83194080730146064432810,⟨326502296581762,0,0,1,0⟩⟩,
  ⟨10106,559374657037464363071338,⟨64358588907355504724,70,16,(-33705162011222390607),37⟩⟩,
  ⟨11389,1142511660611002682048458,⟨560485610555229,0,0,1,0⟩⟩,
  ⟨11402,504992185423600578199498,⟨247735636432278,0,0,1,0⟩⟩,
  ⟨12030,17483103128172574799722,⟨11435655983826,0,0,1,0⟩⟩,
  ⟨12032,591250630796834468263786,⟨386735624931367,0,0,1,0⟩⟩,
  ⟨12157,559374657037464363071338,⟨365885626656504,0,0,1,0⟩⟩,
  ⟨12167,3257529788449700818443370,⟨532685612855411,0,0,1,0⟩⟩,
  ⟨12169,962459677775053244587114,⟨157385643907869,0,0,1,0⟩⟩,
  ⟨12212,99149825389324844610442,⟨546585611705320,0,0,1,0⟩⟩,
  ⟨12215,182916444150335887113610,⟨358935627231549,0,0,1,0⟩⟩,
  ⟨12217,5825805649461588285802,⟨171285642757778,0,0,1,0⟩⟩,
  ⟨12218,261865568616676714607770,⟨171285642757778,0,0,1,0⟩⟩,
  ⟨12222,53763917438971706553226,⟨296385632406959,0,0,1,0⟩⟩,
  ⟨12228,42417440451383422038922,⟨233835637582369,0,0,1,0⟩⟩,
  ⟨12368,61328235430697229562762,⟨338085628956686,0,0,1,0⟩⟩,
  ⟨12371,27288804467932376019850,⟨150435644482915,0,0,1,0⟩⟩,
  ⟨12382,15942327480344091505546,⟨87885649658325,0,0,1,0⟩⟩,
  ⟨12385,84021189405873798591370,⟨463185618605866,0,0,1,0⟩⟩,
  ⟨12388,49981758443108945048458,⟨275535634132095,0,0,1,0⟩⟩,
  ⟨12508,23506645472069614515082,⟨129585646208052,0,0,1,0⟩⟩,
  ⟨12511,91585507397599321600906,⟨504885615155593,0,0,1,0⟩⟩,
  ⟨12514,57546076434834468057994,⟨317235630681822,0,0,1,0⟩⟩,
  ⟨12538,80239030410011037086602,⟨442335620331003,0,0,1,0⟩⟩,
  ⟨12551,34853122459657899029386,⟨192135641032642,0,0,1,0⟩⟩,
  ⟨12554,68892553422422752572298,⟨379785625506412,0,0,1,0⟩⟩,
  ⟨12665,19965403495397635806538,⟨117533904507704,0,16,1,0⟩⟩,
  ⟨13163,30230483686936746079114,⟨166652309807809,0,0,1,0⟩⟩,
  ⟨13166,64269914649701599622026,⟨354302294281579,0,0,1,0⟩⟩,
  ⟨13169,18884006699348461564810,⟨104102314983219,0,0,1,0⟩⟩,
  ⟨13172,86962868624878168650634,⟨479402283930760,0,0,1,0⟩⟩,
  ⟨13175,75616391637289884136330,⟨416852289106170,0,0,1,0⟩⟩,
  ⟨13178,41576960674525030593418,⟨229202304632399,0,0,1,0⟩⟩,
  ⟨13183,3755370715897415545738,⟨20702321883765,0,0,1,0⟩⟩,
  ⟨13186,71834232641427122631562,⟨396002290831306,0,0,1,0⟩⟩,
  ⟨13189,94527186616603691660170,⟨521102280480487,0,0,1,0⟩⟩,
  ⟨13192,60487755653838838117258,⟨333452296006716,0,0,1,0⟩⟩,
  ⟨13195,26448324691073984574346,⟨145802311532945,0,0,1,0⟩⟩,
  ⟨13730,44098400005100204929930,⟨243102303482308,0,0,1,0⟩⟩,
  ⟨13746,32751923017511920415626,⟨180552308657718,0,0,1,0⟩⟩,
  ⟨13749,66791353980276773958538,⟨368202293131488,0,0,1,0⟩⟩,
  ⟨13755,55444876992688489444234,⟨305652298306898,0,0,1,0⟩⟩,
  ⟨13758,21405446029923635901322,⟨118002313833127,0,0,1,0⟩⟩,
  ⟨13921,40316241009237443425162,⟨222252305207445,0,0,1,0⟩⟩,
  ⟨13924,6276810046472589882250,⟨34602320733674,0,0,1,0⟩⟩,
  ⟨13931,97048625947178865996682,⟨535002279330396,0,0,1,0⟩⟩,
  ⟨13933,796560687210369737687050,⟨347352294856625,0,0,1,0⟩⟩,
  ⟨13934,63009194984414012453770,⟨347352294856625,0,0,1,0⟩⟩,
  ⟨13937,28969764021649158910858,⟨159702310382854,0,0,1,0⟩⟩,
  ⟨13960,653118805293204264321034,⟨284802300032035,0,0,1,0⟩⟩,
  ⟨13961,51662717996825727939466,⟨284802300032035,0,0,1,0⟩⟩,
  ⟨13964,17623287034060874396554,⟨97152315558264,0,0,1,0⟩⟩,
  ⟨13967,85702148959590581482378,⟨472452284505805,0,0,1,0⟩⟩,
  ⟨13975,70573512976139535463306,⟨389052291406352,0,0,1,0⟩⟩,
  ⟨13978,36534082013374681920394,⟨201402306932581,0,0,1,0⟩⟩,
  ⟨13981,25187605025786397406090,⟨138852312107991,0,0,1,0⟩⟩,
  ⟨13984,93266466951316104491914,⟨514152281055532,0,0,1,0⟩⟩,
  ⟨14438,962459677775053244587114,⟨140345225021175684800,4,16,65588423373189516857,(-2)⟩⟩,
  ⟨14450,962459677775053244587114,⟨9168378274796651086,0,16,65588423373189516857,(-2)⟩⟩,
  ⟨15957,653118805293204264321034,⟨4365418987526313603,57,15,7211690069968754747,(-95)⟩⟩,
  ⟨17454,3257529788449700818443370,⟨5171864344309970561,0,16,(-27328509738828965357),5⟩⟩,
  ⟨17457,3257529788449700818443370,⟨103554499404094245846,18,16,(-27328509738828965357),5⟩⟩,
  ⟨18335,19965403495397635806538,⟨10293749642376015845,32950,32,7848668023300627865,(-25124)⟩⟩,
  ⟨18335,182916444150335887113610,⟨9096898384484579721,2426,20,23546004069901883595,(-6281)⟩⟩,
  ⟨18337,19965403495397635806538,⟨16442664333612533050,52633,32,7848668023300627865,(-25124)⟩⟩,
  ⟨18337,182916444150335887113610,⟨33692557149430648542,8987,20,23546004069901883595,(-6281)⟩⟩,
  ⟨18571,83194080730146064432810,⟨16458173225059620422,8780,16,(-13347484077517219637),7121⟩⟩,
  ⟨18784,591250630796834468263786,⟨11144692455574152475,8918,21,7848668023300627865,(-6281)⟩⟩,
  ⟨18788,591250630796834468263786,⟨35740351220520221296,28601,21,7848668023300627865,(-6281)⟩⟩
]
private def cert (i B : ℕ) : Option Hit :=
  (certData.find? (fun c=>decide (c.1=i ∧ c.2.1=B))).map (fun c=>c.2.2)

private def decodeChunk := OneFamilyPaperRequestBounds.decodeChunk

private theorem initial_checked : listOK cert 0 TriplingMersenneSupport.initialRequests=true := by decide +kernel
private def chunkOK (i : ℕ) : Bool := listOK cert (2+64*i) (decodeChunk (TriplingMersenneSupport.chunks[i]!))
private theorem checked_0 : chunkOK 0=true := by decide +kernel
private theorem checked_1 : chunkOK 1=true := by decide +kernel
private theorem checked_2 : chunkOK 2=true := by decide +kernel
private theorem checked_3 : chunkOK 3=true := by decide +kernel
private theorem checked_4 : chunkOK 4=true := by decide +kernel
private theorem checked_5 : chunkOK 5=true := by decide +kernel
private theorem checked_6 : chunkOK 6=true := by decide +kernel
private theorem checked_7 : chunkOK 7=true := by decide +kernel
private theorem checked_8 : chunkOK 8=true := by decide +kernel
private theorem checked_9 : chunkOK 9=true := by decide +kernel
private theorem checked_10 : chunkOK 10=true := by decide +kernel
private theorem checked_11 : chunkOK 11=true := by decide +kernel
private theorem checked_12 : chunkOK 12=true := by decide +kernel
private theorem checked_13 : chunkOK 13=true := by decide +kernel
private theorem checked_14 : chunkOK 14=true := by decide +kernel
private theorem checked_15 : chunkOK 15=true := by decide +kernel
private theorem checked_16 : chunkOK 16=true := by decide +kernel
private theorem checked_17 : chunkOK 17=true := by decide +kernel
private theorem checked_18 : chunkOK 18=true := by decide +kernel
private theorem checked_19 : chunkOK 19=true := by decide +kernel
private theorem checked_20 : chunkOK 20=true := by decide +kernel
private theorem checked_21 : chunkOK 21=true := by decide +kernel
private theorem checked_22 : chunkOK 22=true := by decide +kernel
private theorem checked_23 : chunkOK 23=true := by decide +kernel
private theorem checked_24 : chunkOK 24=true := by decide +kernel
private theorem checked_25 : chunkOK 25=true := by decide +kernel
private theorem checked_26 : chunkOK 26=true := by decide +kernel
private theorem checked_27 : chunkOK 27=true := by decide +kernel
private theorem checked_28 : chunkOK 28=true := by decide +kernel
private theorem checked_29 : chunkOK 29=true := by decide +kernel
private theorem checked_30 : chunkOK 30=true := by decide +kernel
private theorem checked_31 : chunkOK 31=true := by decide +kernel
private theorem checked_32 : chunkOK 32=true := by decide +kernel
private theorem checked_33 : chunkOK 33=true := by decide +kernel
private theorem checked_34 : chunkOK 34=true := by decide +kernel
private theorem checked_35 : chunkOK 35=true := by decide +kernel
private theorem checked_36 : chunkOK 36=true := by decide +kernel
private theorem checked_37 : chunkOK 37=true := by decide +kernel
private theorem checked_38 : chunkOK 38=true := by decide +kernel
private theorem checked_39 : chunkOK 39=true := by decide +kernel
private theorem checked_40 : chunkOK 40=true := by decide +kernel
private theorem checked_41 : chunkOK 41=true := by decide +kernel
private theorem checked_42 : chunkOK 42=true := by decide +kernel
private theorem checked_43 : chunkOK 43=true := by decide +kernel
private theorem checked_44 : chunkOK 44=true := by decide +kernel
private theorem checked_45 : chunkOK 45=true := by decide +kernel
private theorem checked_46 : chunkOK 46=true := by decide +kernel
private theorem checked_47 : chunkOK 47=true := by decide +kernel
private theorem checked_48 : chunkOK 48=true := by decide +kernel
private theorem checked_49 : chunkOK 49=true := by decide +kernel
private theorem checked_50 : chunkOK 50=true := by decide +kernel
private theorem checked_51 : chunkOK 51=true := by decide +kernel
private theorem checked_52 : chunkOK 52=true := by decide +kernel
private theorem checked_53 : chunkOK 53=true := by decide +kernel
private theorem checked_54 : chunkOK 54=true := by decide +kernel
private theorem checked_55 : chunkOK 55=true := by decide +kernel
private theorem checked_56 : chunkOK 56=true := by decide +kernel
private theorem checked_57 : chunkOK 57=true := by decide +kernel
private theorem checked_58 : chunkOK 58=true := by decide +kernel
private theorem checked_59 : chunkOK 59=true := by decide +kernel
private theorem checked_60 : chunkOK 60=true := by decide +kernel
private theorem checked_61 : chunkOK 61=true := by decide +kernel
private theorem checked_62 : chunkOK 62=true := by decide +kernel
private theorem checked_63 : chunkOK 63=true := by decide +kernel
private theorem checked_64 : chunkOK 64=true := by decide +kernel
private theorem checked_65 : chunkOK 65=true := by decide +kernel
private theorem checked_66 : chunkOK 66=true := by decide +kernel
private theorem checked_67 : chunkOK 67=true := by decide +kernel
private theorem checked_68 : chunkOK 68=true := by decide +kernel
private theorem checked_69 : chunkOK 69=true := by decide +kernel
private theorem checked_70 : chunkOK 70=true := by decide +kernel
private theorem checked_71 : chunkOK 71=true := by decide +kernel
private theorem checked_72 : chunkOK 72=true := by decide +kernel
private theorem checked_73 : chunkOK 73=true := by decide +kernel
private theorem checked_74 : chunkOK 74=true := by decide +kernel
private theorem checked_75 : chunkOK 75=true := by decide +kernel
private theorem checked_76 : chunkOK 76=true := by decide +kernel
private theorem checked_77 : chunkOK 77=true := by decide +kernel
private theorem checked_78 : chunkOK 78=true := by decide +kernel
private theorem checked_79 : chunkOK 79=true := by decide +kernel
private theorem checked_80 : chunkOK 80=true := by decide +kernel
private theorem checked_81 : chunkOK 81=true := by decide +kernel
private theorem checked_82 : chunkOK 82=true := by decide +kernel
private theorem checked_83 : chunkOK 83=true := by decide +kernel
private theorem checked_84 : chunkOK 84=true := by decide +kernel
private theorem checked_85 : chunkOK 85=true := by decide +kernel
private theorem checked_86 : chunkOK 86=true := by decide +kernel
private theorem checked_87 : chunkOK 87=true := by decide +kernel
private theorem checked_88 : chunkOK 88=true := by decide +kernel
private theorem checked_89 : chunkOK 89=true := by decide +kernel
private theorem checked_90 : chunkOK 90=true := by decide +kernel
private theorem checked_91 : chunkOK 91=true := by decide +kernel
private theorem checked_92 : chunkOK 92=true := by decide +kernel
private theorem checked_93 : chunkOK 93=true := by decide +kernel
private theorem checked_94 : chunkOK 94=true := by decide +kernel
private theorem checked_95 : chunkOK 95=true := by decide +kernel
private theorem checked_96 : chunkOK 96=true := by decide +kernel
private theorem checked_97 : chunkOK 97=true := by decide +kernel
private theorem checked_98 : chunkOK 98=true := by decide +kernel
private theorem checked_99 : chunkOK 99=true := by decide +kernel
private theorem checked_100 : chunkOK 100=true := by decide +kernel
private theorem checked_101 : chunkOK 101=true := by decide +kernel
private theorem checked_102 : chunkOK 102=true := by decide +kernel
private theorem checked_103 : chunkOK 103=true := by decide +kernel
private theorem checked_104 : chunkOK 104=true := by decide +kernel
private theorem checked_105 : chunkOK 105=true := by decide +kernel
private theorem checked_106 : chunkOK 106=true := by decide +kernel
private theorem checked_107 : chunkOK 107=true := by decide +kernel
private theorem checked_108 : chunkOK 108=true := by decide +kernel
private theorem checked_109 : chunkOK 109=true := by decide +kernel
private theorem checked_110 : chunkOK 110=true := by decide +kernel
private theorem checked_111 : chunkOK 111=true := by decide +kernel
private theorem checked_112 : chunkOK 112=true := by decide +kernel
private theorem checked_113 : chunkOK 113=true := by decide +kernel
private theorem checked_114 : chunkOK 114=true := by decide +kernel
private theorem checked_115 : chunkOK 115=true := by decide +kernel
private theorem checked_116 : chunkOK 116=true := by decide +kernel
private theorem checked_117 : chunkOK 117=true := by decide +kernel
private theorem checked_118 : chunkOK 118=true := by decide +kernel
private theorem checked_119 : chunkOK 119=true := by decide +kernel
private theorem checked_120 : chunkOK 120=true := by decide +kernel
private theorem checked_121 : chunkOK 121=true := by decide +kernel
private theorem checked_122 : chunkOK 122=true := by decide +kernel
private theorem checked_123 : chunkOK 123=true := by decide +kernel
private theorem checked_124 : chunkOK 124=true := by decide +kernel
private theorem checked_125 : chunkOK 125=true := by decide +kernel
private theorem checked_126 : chunkOK 126=true := by decide +kernel
private theorem checked_127 : chunkOK 127=true := by decide +kernel
private theorem checked_128 : chunkOK 128=true := by decide +kernel
private theorem checked_129 : chunkOK 129=true := by decide +kernel
private theorem checked_130 : chunkOK 130=true := by decide +kernel
private theorem checked_131 : chunkOK 131=true := by decide +kernel
private theorem checked_132 : chunkOK 132=true := by decide +kernel
private theorem checked_133 : chunkOK 133=true := by decide +kernel
private theorem checked_134 : chunkOK 134=true := by decide +kernel
private theorem checked_135 : chunkOK 135=true := by decide +kernel
private theorem checked_136 : chunkOK 136=true := by decide +kernel
private theorem checked_137 : chunkOK 137=true := by decide +kernel
private theorem checked_138 : chunkOK 138=true := by decide +kernel
private theorem checked_139 : chunkOK 139=true := by decide +kernel
private theorem checked_140 : chunkOK 140=true := by decide +kernel
private theorem checked_141 : chunkOK 141=true := by decide +kernel
private theorem checked_142 : chunkOK 142=true := by decide +kernel
private theorem checked_143 : chunkOK 143=true := by decide +kernel
private theorem checked_144 : chunkOK 144=true := by decide +kernel
private theorem checked_145 : chunkOK 145=true := by decide +kernel
private theorem checked_146 : chunkOK 146=true := by decide +kernel
private theorem checked_147 : chunkOK 147=true := by decide +kernel
private theorem checked_148 : chunkOK 148=true := by decide +kernel
private theorem checked_149 : chunkOK 149=true := by decide +kernel
private theorem checked_150 : chunkOK 150=true := by decide +kernel
private theorem checked_151 : chunkOK 151=true := by decide +kernel
private theorem checked_152 : chunkOK 152=true := by decide +kernel
private theorem checked_153 : chunkOK 153=true := by decide +kernel
private theorem checked_154 : chunkOK 154=true := by decide +kernel
private theorem checked_155 : chunkOK 155=true := by decide +kernel
private theorem checked_156 : chunkOK 156=true := by decide +kernel
private theorem checked_157 : chunkOK 157=true := by decide +kernel
private theorem checked_158 : chunkOK 158=true := by decide +kernel
private theorem checked_159 : chunkOK 159=true := by decide +kernel
private theorem checked_160 : chunkOK 160=true := by decide +kernel
private theorem checked_161 : chunkOK 161=true := by decide +kernel
private theorem checked_162 : chunkOK 162=true := by decide +kernel
private theorem checked_163 : chunkOK 163=true := by decide +kernel
private theorem checked_164 : chunkOK 164=true := by decide +kernel
private theorem checked_165 : chunkOK 165=true := by decide +kernel
private theorem checked_166 : chunkOK 166=true := by decide +kernel
private theorem checked_167 : chunkOK 167=true := by decide +kernel
private theorem checked_168 : chunkOK 168=true := by decide +kernel
private theorem checked_169 : chunkOK 169=true := by decide +kernel
private theorem checked_170 : chunkOK 170=true := by decide +kernel
private theorem checked_171 : chunkOK 171=true := by decide +kernel
private theorem checked_172 : chunkOK 172=true := by decide +kernel
private theorem checked_173 : chunkOK 173=true := by decide +kernel
private theorem checked_174 : chunkOK 174=true := by decide +kernel
private theorem checked_175 : chunkOK 175=true := by decide +kernel
private theorem checked_176 : chunkOK 176=true := by decide +kernel
private theorem checked_177 : chunkOK 177=true := by decide +kernel
private theorem checked_178 : chunkOK 178=true := by decide +kernel
private theorem checked_179 : chunkOK 179=true := by decide +kernel
private theorem checked_180 : chunkOK 180=true := by decide +kernel
private theorem checked_181 : chunkOK 181=true := by decide +kernel
private theorem checked_182 : chunkOK 182=true := by decide +kernel
private theorem checked_183 : chunkOK 183=true := by decide +kernel
private theorem checked_184 : chunkOK 184=true := by decide +kernel
private theorem checked_185 : chunkOK 185=true := by decide +kernel
private theorem checked_186 : chunkOK 186=true := by decide +kernel
private theorem checked_187 : chunkOK 187=true := by decide +kernel
private theorem checked_188 : chunkOK 188=true := by decide +kernel
private theorem checked_189 : chunkOK 189=true := by decide +kernel
private theorem checked_190 : chunkOK 190=true := by decide +kernel
private theorem checked_191 : chunkOK 191=true := by decide +kernel
private theorem checked_192 : chunkOK 192=true := by decide +kernel
private theorem checked_193 : chunkOK 193=true := by decide +kernel
private theorem checked_194 : chunkOK 194=true := by decide +kernel
private theorem checked_195 : chunkOK 195=true := by decide +kernel
private theorem checked_196 : chunkOK 196=true := by decide +kernel
private theorem checked_197 : chunkOK 197=true := by decide +kernel
private theorem checked_198 : chunkOK 198=true := by decide +kernel
private theorem checked_199 : chunkOK 199=true := by decide +kernel
private theorem checked_200 : chunkOK 200=true := by decide +kernel
private theorem checked_201 : chunkOK 201=true := by decide +kernel
private theorem checked_202 : chunkOK 202=true := by decide +kernel
private theorem checked_203 : chunkOK 203=true := by decide +kernel
private theorem checked_204 : chunkOK 204=true := by decide +kernel
private theorem checked_205 : chunkOK 205=true := by decide +kernel
private theorem checked_206 : chunkOK 206=true := by decide +kernel
private theorem checked_207 : chunkOK 207=true := by decide +kernel
private theorem checked_208 : chunkOK 208=true := by decide +kernel
private theorem checked_209 : chunkOK 209=true := by decide +kernel
private theorem checked_210 : chunkOK 210=true := by decide +kernel
private theorem checked_211 : chunkOK 211=true := by decide +kernel
private theorem checked_212 : chunkOK 212=true := by decide +kernel
private theorem checked_213 : chunkOK 213=true := by decide +kernel
private theorem checked_214 : chunkOK 214=true := by decide +kernel
private theorem checked_215 : chunkOK 215=true := by decide +kernel
private theorem checked_216 : chunkOK 216=true := by decide +kernel
private theorem checked_217 : chunkOK 217=true := by decide +kernel
private theorem checked_218 : chunkOK 218=true := by decide +kernel
private theorem checked_219 : chunkOK 219=true := by decide +kernel
private theorem checked_220 : chunkOK 220=true := by decide +kernel
private theorem checked_221 : chunkOK 221=true := by decide +kernel
private theorem checked_222 : chunkOK 222=true := by decide +kernel
private theorem checked_223 : chunkOK 223=true := by decide +kernel
private theorem checked_224 : chunkOK 224=true := by decide +kernel
private theorem checked_225 : chunkOK 225=true := by decide +kernel
private theorem checked_226 : chunkOK 226=true := by decide +kernel
private theorem checked_227 : chunkOK 227=true := by decide +kernel
private theorem checked_228 : chunkOK 228=true := by decide +kernel
private theorem checked_229 : chunkOK 229=true := by decide +kernel
private theorem checked_230 : chunkOK 230=true := by decide +kernel
private theorem checked_231 : chunkOK 231=true := by decide +kernel
private theorem checked_232 : chunkOK 232=true := by decide +kernel
private theorem checked_233 : chunkOK 233=true := by decide +kernel
private theorem checked_234 : chunkOK 234=true := by decide +kernel
private theorem checked_235 : chunkOK 235=true := by decide +kernel
private theorem checked_236 : chunkOK 236=true := by decide +kernel
private theorem checked_237 : chunkOK 237=true := by decide +kernel
private theorem checked_238 : chunkOK 238=true := by decide +kernel
private theorem checked_239 : chunkOK 239=true := by decide +kernel
private theorem checked_240 : chunkOK 240=true := by decide +kernel
private theorem checked_241 : chunkOK 241=true := by decide +kernel
private theorem checked_242 : chunkOK 242=true := by decide +kernel
private theorem checked_243 : chunkOK 243=true := by decide +kernel
private theorem checked_244 : chunkOK 244=true := by decide +kernel
private theorem checked_245 : chunkOK 245=true := by decide +kernel
private theorem checked_246 : chunkOK 246=true := by decide +kernel
private theorem checked_247 : chunkOK 247=true := by decide +kernel
private theorem checked_248 : chunkOK 248=true := by decide +kernel
private theorem checked_249 : chunkOK 249=true := by decide +kernel
private theorem checked_250 : chunkOK 250=true := by decide +kernel
private theorem checked_251 : chunkOK 251=true := by decide +kernel
private theorem checked_252 : chunkOK 252=true := by decide +kernel
private theorem checked_253 : chunkOK 253=true := by decide +kernel
private theorem checked_254 : chunkOK 254=true := by decide +kernel
private theorem checked_255 : chunkOK 255=true := by decide +kernel
private theorem checked_256 : chunkOK 256=true := by decide +kernel
private theorem checked_257 : chunkOK 257=true := by decide +kernel
private theorem checked_258 : chunkOK 258=true := by decide +kernel
private theorem checked_259 : chunkOK 259=true := by decide +kernel
private theorem checked_260 : chunkOK 260=true := by decide +kernel
private theorem checked_261 : chunkOK 261=true := by decide +kernel
private theorem checked_262 : chunkOK 262=true := by decide +kernel
private theorem checked_263 : chunkOK 263=true := by decide +kernel
private theorem checked_264 : chunkOK 264=true := by decide +kernel
private theorem checked_265 : chunkOK 265=true := by decide +kernel
private theorem checked_266 : chunkOK 266=true := by decide +kernel
private theorem checked_267 : chunkOK 267=true := by decide +kernel
private theorem checked_268 : chunkOK 268=true := by decide +kernel
private theorem checked_269 : chunkOK 269=true := by decide +kernel
private theorem checked_270 : chunkOK 270=true := by decide +kernel
private theorem checked_271 : chunkOK 271=true := by decide +kernel
private theorem checked_272 : chunkOK 272=true := by decide +kernel
private theorem checked_273 : chunkOK 273=true := by decide +kernel
private theorem checked_274 : chunkOK 274=true := by decide +kernel
private theorem checked_275 : chunkOK 275=true := by decide +kernel
private theorem checked_276 : chunkOK 276=true := by decide +kernel
private theorem checked_277 : chunkOK 277=true := by decide +kernel
private theorem checked_278 : chunkOK 278=true := by decide +kernel
private theorem checked_279 : chunkOK 279=true := by decide +kernel
private theorem checked_280 : chunkOK 280=true := by decide +kernel
private theorem checked_281 : chunkOK 281=true := by decide +kernel
private theorem checked_282 : chunkOK 282=true := by decide +kernel
private theorem checked_283 : chunkOK 283=true := by decide +kernel
private theorem checked_284 : chunkOK 284=true := by decide +kernel
private theorem checked_285 : chunkOK 285=true := by decide +kernel
private theorem checked_286 : chunkOK 286=true := by decide +kernel
private theorem checked_287 : chunkOK 287=true := by decide +kernel
private theorem checked_288 : chunkOK 288=true := by decide +kernel
private theorem checked_289 : chunkOK 289=true := by decide +kernel
private theorem checked_290 : chunkOK 290=true := by decide +kernel
private theorem checked_291 : chunkOK 291=true := by decide +kernel
private theorem checked_292 : chunkOK 292=true := by decide +kernel
private theorem checked_293 : chunkOK 293=true := by decide +kernel
private theorem checked_294 : chunkOK 294=true := by decide +kernel
private theorem chunk_count : TriplingMersenneSupport.chunks.length=295 := by decide +kernel
private theorem all_checked : ∀ i : Fin 295, chunkOK i.val=true := by
  intro i
  fin_cases i
  · exact checked_0
  · exact checked_1
  · exact checked_2
  · exact checked_3
  · exact checked_4
  · exact checked_5
  · exact checked_6
  · exact checked_7
  · exact checked_8
  · exact checked_9
  · exact checked_10
  · exact checked_11
  · exact checked_12
  · exact checked_13
  · exact checked_14
  · exact checked_15
  · exact checked_16
  · exact checked_17
  · exact checked_18
  · exact checked_19
  · exact checked_20
  · exact checked_21
  · exact checked_22
  · exact checked_23
  · exact checked_24
  · exact checked_25
  · exact checked_26
  · exact checked_27
  · exact checked_28
  · exact checked_29
  · exact checked_30
  · exact checked_31
  · exact checked_32
  · exact checked_33
  · exact checked_34
  · exact checked_35
  · exact checked_36
  · exact checked_37
  · exact checked_38
  · exact checked_39
  · exact checked_40
  · exact checked_41
  · exact checked_42
  · exact checked_43
  · exact checked_44
  · exact checked_45
  · exact checked_46
  · exact checked_47
  · exact checked_48
  · exact checked_49
  · exact checked_50
  · exact checked_51
  · exact checked_52
  · exact checked_53
  · exact checked_54
  · exact checked_55
  · exact checked_56
  · exact checked_57
  · exact checked_58
  · exact checked_59
  · exact checked_60
  · exact checked_61
  · exact checked_62
  · exact checked_63
  · exact checked_64
  · exact checked_65
  · exact checked_66
  · exact checked_67
  · exact checked_68
  · exact checked_69
  · exact checked_70
  · exact checked_71
  · exact checked_72
  · exact checked_73
  · exact checked_74
  · exact checked_75
  · exact checked_76
  · exact checked_77
  · exact checked_78
  · exact checked_79
  · exact checked_80
  · exact checked_81
  · exact checked_82
  · exact checked_83
  · exact checked_84
  · exact checked_85
  · exact checked_86
  · exact checked_87
  · exact checked_88
  · exact checked_89
  · exact checked_90
  · exact checked_91
  · exact checked_92
  · exact checked_93
  · exact checked_94
  · exact checked_95
  · exact checked_96
  · exact checked_97
  · exact checked_98
  · exact checked_99
  · exact checked_100
  · exact checked_101
  · exact checked_102
  · exact checked_103
  · exact checked_104
  · exact checked_105
  · exact checked_106
  · exact checked_107
  · exact checked_108
  · exact checked_109
  · exact checked_110
  · exact checked_111
  · exact checked_112
  · exact checked_113
  · exact checked_114
  · exact checked_115
  · exact checked_116
  · exact checked_117
  · exact checked_118
  · exact checked_119
  · exact checked_120
  · exact checked_121
  · exact checked_122
  · exact checked_123
  · exact checked_124
  · exact checked_125
  · exact checked_126
  · exact checked_127
  · exact checked_128
  · exact checked_129
  · exact checked_130
  · exact checked_131
  · exact checked_132
  · exact checked_133
  · exact checked_134
  · exact checked_135
  · exact checked_136
  · exact checked_137
  · exact checked_138
  · exact checked_139
  · exact checked_140
  · exact checked_141
  · exact checked_142
  · exact checked_143
  · exact checked_144
  · exact checked_145
  · exact checked_146
  · exact checked_147
  · exact checked_148
  · exact checked_149
  · exact checked_150
  · exact checked_151
  · exact checked_152
  · exact checked_153
  · exact checked_154
  · exact checked_155
  · exact checked_156
  · exact checked_157
  · exact checked_158
  · exact checked_159
  · exact checked_160
  · exact checked_161
  · exact checked_162
  · exact checked_163
  · exact checked_164
  · exact checked_165
  · exact checked_166
  · exact checked_167
  · exact checked_168
  · exact checked_169
  · exact checked_170
  · exact checked_171
  · exact checked_172
  · exact checked_173
  · exact checked_174
  · exact checked_175
  · exact checked_176
  · exact checked_177
  · exact checked_178
  · exact checked_179
  · exact checked_180
  · exact checked_181
  · exact checked_182
  · exact checked_183
  · exact checked_184
  · exact checked_185
  · exact checked_186
  · exact checked_187
  · exact checked_188
  · exact checked_189
  · exact checked_190
  · exact checked_191
  · exact checked_192
  · exact checked_193
  · exact checked_194
  · exact checked_195
  · exact checked_196
  · exact checked_197
  · exact checked_198
  · exact checked_199
  · exact checked_200
  · exact checked_201
  · exact checked_202
  · exact checked_203
  · exact checked_204
  · exact checked_205
  · exact checked_206
  · exact checked_207
  · exact checked_208
  · exact checked_209
  · exact checked_210
  · exact checked_211
  · exact checked_212
  · exact checked_213
  · exact checked_214
  · exact checked_215
  · exact checked_216
  · exact checked_217
  · exact checked_218
  · exact checked_219
  · exact checked_220
  · exact checked_221
  · exact checked_222
  · exact checked_223
  · exact checked_224
  · exact checked_225
  · exact checked_226
  · exact checked_227
  · exact checked_228
  · exact checked_229
  · exact checked_230
  · exact checked_231
  · exact checked_232
  · exact checked_233
  · exact checked_234
  · exact checked_235
  · exact checked_236
  · exact checked_237
  · exact checked_238
  · exact checked_239
  · exact checked_240
  · exact checked_241
  · exact checked_242
  · exact checked_243
  · exact checked_244
  · exact checked_245
  · exact checked_246
  · exact checked_247
  · exact checked_248
  · exact checked_249
  · exact checked_250
  · exact checked_251
  · exact checked_252
  · exact checked_253
  · exact checked_254
  · exact checked_255
  · exact checked_256
  · exact checked_257
  · exact checked_258
  · exact checked_259
  · exact checked_260
  · exact checked_261
  · exact checked_262
  · exact checked_263
  · exact checked_264
  · exact checked_265
  · exact checked_266
  · exact checked_267
  · exact checked_268
  · exact checked_269
  · exact checked_270
  · exact checked_271
  · exact checked_272
  · exact checked_273
  · exact checked_274
  · exact checked_275
  · exact checked_276
  · exact checked_277
  · exact checked_278
  · exact checked_279
  · exact checked_280
  · exact checked_281
  · exact checked_282
  · exact checked_283
  · exact checked_284
  · exact checked_285
  · exact checked_286
  · exact checked_287
  · exact checked_288
  · exact checked_289
  · exact checked_290
  · exact checked_291
  · exact checked_292
  · exact checked_293
  · exact checked_294

private theorem all_requests (B S : ℕ) (hf : (B,S) ∈ families) :
    ∀ q∈TriplingMersenneSupport.paperRequests,
    ∀ t n, parent q t=B+S*n → Good (source q t) := by
  intro q mem
  change q∈TriplingMersenneSupport.initialRequests ++
    TriplingMersenneSupport.chunks.flatMap decodeChunk at mem
  rcases List.mem_append.mp mem with mem | mem
  · exact list_sound cert 0 _ initial_checked B S hf q mem
  · obtain ⟨c,cm,qm⟩ := List.mem_flatMap.mp mem
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp cm
    have small : i<295 := by simpa only [chunk_count] using hi
    have checked := all_checked ⟨i,small⟩
    change listOK cert (2+64*i) (decodeChunk (TriplingMersenneSupport.chunks[i]!))=true at checked
    rw [getElem!_pos TriplingMersenneSupport.chunks i hi,eq] at checked
    exact list_sound cert (2+64*i) _ checked B S hf q qm

theorem additional_offset_not_requested (B S n : ℕ)
    (family : (B, S) ∈
      (([8, 14, 37, 41, 44, 50, 55, 59, 62, 64, 68, 71, 77, 82, 86, 95, 98, 100, 104, 118, 122, 127, 131, 136, 143, 145, 149, 152, 158, 163, 167, 170, 179, 190, 199, 203, 206, 217, 221, 224, 230, 235] : List ℕ).map
        (fun r => (393451608463849763722 + 420239888429195722752 * r,
          102118292888294560628736)) ++
       [(15195413550432741474250, 17930235239645684170752),
        (5825805649461588285802, 19147179916555230117888),
        (19965403495397635806538, 23906980319527578894336),
        (59751576262543186667386, 60514543933804184076288),
        (83194080730146064432810, 143441881917165473366016),
        (182916444150335887113610, 286883763834330946732032),
        (17483103128172574799722, 860651291502992840196096),
        (261865568616676714607770, 860651291502992840196096),
        (559374657037464363071338, 860651291502992840196096),
        (591250630796834468263786, 860651291502992840196096),
        (504992185423600578199498, 1147535055337323786928128),
        (1142511660611002682048458, 1147535055337323786928128),
        (653118805293204264321034, 1290976937254489260294144),
        (796560687210369737687050, 1290976937254489260294144),
        (962459677775053244587114, 3442605166011971360784384),
        (3257529788449700818443370, 3442605166011971360784384)])) :
    ¬ OneFamilyOffsetSourceBypass.SStarAvoidOffset (B + S * n) := by
  intro requested
  obtain ⟨q,mem,t,_,contact,_,live,_,avoid⟩ := requested
  have checked := all_requests B S family q mem t n contact
  rcases checked with drop | ray
  · unfold OneFamilyRetainedSource.live at live
    rw [drop] at live
    contradiction
  · apply avoid
    simpa only [offsetSourceBase] using ray

end CollatzConjecture.OneFamilyAdditionalOffsetParentOmission
