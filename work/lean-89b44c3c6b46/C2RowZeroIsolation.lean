import Collatz.Community.Ledger.OneFamilyPaperRequestBounds
import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy

/-!
# Row-0 isolation of `C_2` (part lean-89b44c3c6b46)

`C_2 = {B : B % 4096 = 1370 ∧ B % 3^46 = 4420194274843909107949}` (n-8e53c4c3a2 §4,
`C2LowerArm`, lean-f3d158c82c5d by @vadymshvydun). Item (c) there: on every row `r ≠ 0` of
`TriplingMersenneSupport.paperRequests`, `FullHorizonOccupancy.cofinalTest [r] cs = false`.

Instead of enumerating `List.range d` (with `d` of order `4096·3^46/gcd`), we use a per-ray
obstruction: if `P + D t ≡ a (mod m)` then `P ≡ a (mod gcd m D)`. For every row other than
row 0 one of the two congruences of `C_2` fails this test (`obstructed`), so no parent of
that ray lies in `C_2` at all. This is checked over the packed table chunk by chunk with
the decoder `OneFamilyPaperRequestBounds.decodeChunk` (same chunked pattern as
`paper_checked` there).

Results (stronger than asked: the non-row-0 part of `S ∩ C_2` is empty, not just finite):
* `cofinalTest_row_ne_zero`, `cofinalTest_index`, `cofinalTest_tail`: the requested statements.
* `sparse_tail_false`: for every fuel and every `c ∈ C_2`, `sparse fuel paperRequests.tail c = false`.
* `S_iff_row0_on_C2`: on `C_2`, `S c ↔ liveRay Nat.size row0 c = true` (row 0 = ⟨615,576,154,144⟩).
-/

namespace CollatzConjecture.C2RowZeroIsolation
open TriplingOneFamilySparseRequests TriplingMersenneSupport FullHorizonOccupancy
open OneFamilyPaperRequestBounds (decodeChunk)
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

/-- The two congruences of `C_2`. -/
def cs : List (ℕ × ℕ) := [(4096,1370),(3^46,4420194274843909107949)]

/-- Row 0 of the paper table. -/
def row0 : RequestRay := ⟨615,576,154,144⟩

/-- Some congruence of `C_2` is incompatible with the ray's parent progression. -/
def obstructed (r : RequestRay) : Bool :=
  cs.any (fun c => r.parentBase % Nat.gcd c.1 r.parentStride !=
    c.2 % Nat.gcd c.1 r.parentStride)

theorem modEq_gcd {P D t m a : ℕ} (h : P + D * t ≡ a [MOD m]) :
    P % Nat.gcd m D = a % Nat.gcd m D := by
  have h1 : P + D * t ≡ a [MOD Nat.gcd m D] := Nat.ModEq.of_dvd (Nat.gcd_dvd_left m D) h
  have h2 : (P + D * t) % Nat.gcd m D = P % Nat.gcd m D := by
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_right m D
    calc (P + D * t) % Nat.gcd m D = (P + Nat.gcd m D * (k * t)) % Nat.gcd m D := by
          rw [← Nat.mul_assoc, ← hk]
      _ = P % Nat.gcd m D := Nat.add_mul_mod_self_left _ _ _
  exact (show Nat.ModEq (Nat.gcd m D) (P + D * t) P from h2).symm.trans h1

theorem not_parentCylinder {r : RequestRay} (h : obstructed r = true) (t : ℕ) :
    ¬ ParentCylinder cs (parent r t) := by
  intro hc
  obtain ⟨c, hc', hne⟩ := List.any_eq_true.mp h
  have e := modEq_gcd (P := r.parentBase) (D := r.parentStride) (t := t) (hc c hc')
  have hne' : (r.parentBase % Nat.gcd c.1 r.parentStride !=
      c.2 % Nat.gcd c.1 r.parentStride) = true := hne
  rw [e] at hne'
  simp at hne'

theorem cofinalTest_single {r : RequestRay} (h : obstructed r = true) :
    cofinalTest [r] cs = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  obtain ⟨r', hr', hu⟩ := List.any_eq_true.mp ht
  rw [List.mem_singleton] at hr'
  subst hr'
  obtain ⟨u, _, hu⟩ := List.any_eq_true.mp hu
  rw [Bool.and_eq_true] at hu
  have hin := inCylinder_iff.mp hu.1
  exact not_parentCylinder h u (fun c hc => hin c (List.mem_cons_of_mem _ hc))

theorem cofinalTest_false_of_all {rays : List RequestRay} (h : rays.all obstructed = true) :
    cofinalTest rays cs = false := by
  apply Bool.eq_false_iff.mpr
  intro ht
  obtain ⟨r, hr, hu⟩ := List.any_eq_true.mp ht
  have e : cofinalTest [r] cs = true :=
    List.any_eq_true.mpr ⟨r, List.mem_singleton_self r, hu⟩
  rw [cofinalTest_single (List.all_eq_true.mp h r hr)] at e
  exact absurd e (by decide)

theorem liveRay_false {r : RequestRay} (h : obstructed r = true) (fuel : ℕ → ℕ) {c : ℕ}
    (hc : ParentCylinder cs c) : liveRay fuel r c = false := by
  apply Bool.eq_false_iff.mpr
  intro hl
  have hs : sparse fuel [r] c = true :=
    List.any_eq_true.mpr ⟨r, List.mem_singleton_self r, hl⟩
  obtain ⟨r', hr', t, _, heq, _, _⟩ := sparse_iff.mp hs
  rw [List.mem_singleton] at hr'
  subst hr'
  exact not_parentCylinder h t (by rw [heq]; exact hc)

theorem sparse_false_of_all {rays : List RequestRay} (h : rays.all obstructed = true)
    (fuel : ℕ → ℕ) {c : ℕ} (hc : ParentCylinder cs c) : sparse fuel rays c = false := by
  apply Bool.eq_false_iff.mpr
  intro hs
  obtain ⟨r, hr, hl⟩ := List.any_eq_true.mp hs
  rw [liveRay_false (List.all_eq_true.mp h r hr) fuel hc] at hl
  exact absurd hl (by decide)

private theorem chunk_count : chunks.length = 295 := by decide +kernel

def chunkObstructed (r : ℕ × ℕ × String) : Bool := (decodeChunk r).all obstructed

def obsAt (i : ℕ) : Bool := chunkObstructed (chunks[i]!)

theorem tail_eq : paperRequests.tail = [mersenneRay] ++ chunks.flatMap decodeChunk := rfl

theorem tail_obstructed_of_all (allObs : ∀ i : Fin 295, obsAt i.val = true) :
    paperRequests.tail.all obstructed = true := by
  have checkedChunks : chunks.all chunkObstructed = true := by
    apply List.all_eq_true.mpr
    intro c mem
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
    have small : i < 295 := by simpa only [chunk_count] using hi
    have checked := allObs ⟨i, small⟩
    change chunkObstructed (chunks[i]!) = true at checked
    rw [getElem!_pos chunks i hi, eq] at checked
    exact checked
  rw [tail_eq, List.all_append, List.all_flatMap]
  change ([mersenneRay].all obstructed && chunks.all chunkObstructed) = true
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, checkedChunks⟩

private theorem obs_000 : obsAt 0 = true := by decide +kernel

private theorem obs_001 : obsAt 1 = true := by decide +kernel

private theorem obs_002 : obsAt 2 = true := by decide +kernel

private theorem obs_003 : obsAt 3 = true := by decide +kernel

private theorem obs_004 : obsAt 4 = true := by decide +kernel

private theorem obs_005 : obsAt 5 = true := by decide +kernel

private theorem obs_006 : obsAt 6 = true := by decide +kernel

private theorem obs_007 : obsAt 7 = true := by decide +kernel

private theorem obs_008 : obsAt 8 = true := by decide +kernel

private theorem obs_009 : obsAt 9 = true := by decide +kernel

private theorem obs_010 : obsAt 10 = true := by decide +kernel

private theorem obs_011 : obsAt 11 = true := by decide +kernel

private theorem obs_012 : obsAt 12 = true := by decide +kernel

private theorem obs_013 : obsAt 13 = true := by decide +kernel

private theorem obs_014 : obsAt 14 = true := by decide +kernel

private theorem obs_015 : obsAt 15 = true := by decide +kernel

private theorem obs_016 : obsAt 16 = true := by decide +kernel

private theorem obs_017 : obsAt 17 = true := by decide +kernel

private theorem obs_018 : obsAt 18 = true := by decide +kernel

private theorem obs_019 : obsAt 19 = true := by decide +kernel

private theorem obs_020 : obsAt 20 = true := by decide +kernel

private theorem obs_021 : obsAt 21 = true := by decide +kernel

private theorem obs_022 : obsAt 22 = true := by decide +kernel

private theorem obs_023 : obsAt 23 = true := by decide +kernel

private theorem obs_024 : obsAt 24 = true := by decide +kernel

private theorem obs_025 : obsAt 25 = true := by decide +kernel

private theorem obs_026 : obsAt 26 = true := by decide +kernel

private theorem obs_027 : obsAt 27 = true := by decide +kernel

private theorem obs_028 : obsAt 28 = true := by decide +kernel

private theorem obs_029 : obsAt 29 = true := by decide +kernel

private theorem obs_030 : obsAt 30 = true := by decide +kernel

private theorem obs_031 : obsAt 31 = true := by decide +kernel

private theorem obs_032 : obsAt 32 = true := by decide +kernel

private theorem obs_033 : obsAt 33 = true := by decide +kernel

private theorem obs_034 : obsAt 34 = true := by decide +kernel

private theorem obs_035 : obsAt 35 = true := by decide +kernel

private theorem obs_036 : obsAt 36 = true := by decide +kernel

private theorem obs_037 : obsAt 37 = true := by decide +kernel

private theorem obs_038 : obsAt 38 = true := by decide +kernel

private theorem obs_039 : obsAt 39 = true := by decide +kernel

private theorem obs_040 : obsAt 40 = true := by decide +kernel

private theorem obs_041 : obsAt 41 = true := by decide +kernel

private theorem obs_042 : obsAt 42 = true := by decide +kernel

private theorem obs_043 : obsAt 43 = true := by decide +kernel

private theorem obs_044 : obsAt 44 = true := by decide +kernel

private theorem obs_045 : obsAt 45 = true := by decide +kernel

private theorem obs_046 : obsAt 46 = true := by decide +kernel

private theorem obs_047 : obsAt 47 = true := by decide +kernel

private theorem obs_048 : obsAt 48 = true := by decide +kernel

private theorem obs_049 : obsAt 49 = true := by decide +kernel

private theorem obs_050 : obsAt 50 = true := by decide +kernel

private theorem obs_051 : obsAt 51 = true := by decide +kernel

private theorem obs_052 : obsAt 52 = true := by decide +kernel

private theorem obs_053 : obsAt 53 = true := by decide +kernel

private theorem obs_054 : obsAt 54 = true := by decide +kernel

private theorem obs_055 : obsAt 55 = true := by decide +kernel

private theorem obs_056 : obsAt 56 = true := by decide +kernel

private theorem obs_057 : obsAt 57 = true := by decide +kernel

private theorem obs_058 : obsAt 58 = true := by decide +kernel

private theorem obs_059 : obsAt 59 = true := by decide +kernel

private theorem obs_060 : obsAt 60 = true := by decide +kernel

private theorem obs_061 : obsAt 61 = true := by decide +kernel

private theorem obs_062 : obsAt 62 = true := by decide +kernel

private theorem obs_063 : obsAt 63 = true := by decide +kernel

private theorem obs_064 : obsAt 64 = true := by decide +kernel

private theorem obs_065 : obsAt 65 = true := by decide +kernel

private theorem obs_066 : obsAt 66 = true := by decide +kernel

private theorem obs_067 : obsAt 67 = true := by decide +kernel

private theorem obs_068 : obsAt 68 = true := by decide +kernel

private theorem obs_069 : obsAt 69 = true := by decide +kernel

private theorem obs_070 : obsAt 70 = true := by decide +kernel

private theorem obs_071 : obsAt 71 = true := by decide +kernel

private theorem obs_072 : obsAt 72 = true := by decide +kernel

private theorem obs_073 : obsAt 73 = true := by decide +kernel

private theorem obs_074 : obsAt 74 = true := by decide +kernel

private theorem obs_075 : obsAt 75 = true := by decide +kernel

private theorem obs_076 : obsAt 76 = true := by decide +kernel

private theorem obs_077 : obsAt 77 = true := by decide +kernel

private theorem obs_078 : obsAt 78 = true := by decide +kernel

private theorem obs_079 : obsAt 79 = true := by decide +kernel

private theorem obs_080 : obsAt 80 = true := by decide +kernel

private theorem obs_081 : obsAt 81 = true := by decide +kernel

private theorem obs_082 : obsAt 82 = true := by decide +kernel

private theorem obs_083 : obsAt 83 = true := by decide +kernel

private theorem obs_084 : obsAt 84 = true := by decide +kernel

private theorem obs_085 : obsAt 85 = true := by decide +kernel

private theorem obs_086 : obsAt 86 = true := by decide +kernel

private theorem obs_087 : obsAt 87 = true := by decide +kernel

private theorem obs_088 : obsAt 88 = true := by decide +kernel

private theorem obs_089 : obsAt 89 = true := by decide +kernel

private theorem obs_090 : obsAt 90 = true := by decide +kernel

private theorem obs_091 : obsAt 91 = true := by decide +kernel

private theorem obs_092 : obsAt 92 = true := by decide +kernel

private theorem obs_093 : obsAt 93 = true := by decide +kernel

private theorem obs_094 : obsAt 94 = true := by decide +kernel

private theorem obs_095 : obsAt 95 = true := by decide +kernel

private theorem obs_096 : obsAt 96 = true := by decide +kernel

private theorem obs_097 : obsAt 97 = true := by decide +kernel

private theorem obs_098 : obsAt 98 = true := by decide +kernel

private theorem obs_099 : obsAt 99 = true := by decide +kernel

private theorem obs_100 : obsAt 100 = true := by decide +kernel

private theorem obs_101 : obsAt 101 = true := by decide +kernel

private theorem obs_102 : obsAt 102 = true := by decide +kernel

private theorem obs_103 : obsAt 103 = true := by decide +kernel

private theorem obs_104 : obsAt 104 = true := by decide +kernel

private theorem obs_105 : obsAt 105 = true := by decide +kernel

private theorem obs_106 : obsAt 106 = true := by decide +kernel

private theorem obs_107 : obsAt 107 = true := by decide +kernel

private theorem obs_108 : obsAt 108 = true := by decide +kernel

private theorem obs_109 : obsAt 109 = true := by decide +kernel

private theorem obs_110 : obsAt 110 = true := by decide +kernel

private theorem obs_111 : obsAt 111 = true := by decide +kernel

private theorem obs_112 : obsAt 112 = true := by decide +kernel

private theorem obs_113 : obsAt 113 = true := by decide +kernel

private theorem obs_114 : obsAt 114 = true := by decide +kernel

private theorem obs_115 : obsAt 115 = true := by decide +kernel

private theorem obs_116 : obsAt 116 = true := by decide +kernel

private theorem obs_117 : obsAt 117 = true := by decide +kernel

private theorem obs_118 : obsAt 118 = true := by decide +kernel

private theorem obs_119 : obsAt 119 = true := by decide +kernel

private theorem obs_120 : obsAt 120 = true := by decide +kernel

private theorem obs_121 : obsAt 121 = true := by decide +kernel

private theorem obs_122 : obsAt 122 = true := by decide +kernel

private theorem obs_123 : obsAt 123 = true := by decide +kernel

private theorem obs_124 : obsAt 124 = true := by decide +kernel

private theorem obs_125 : obsAt 125 = true := by decide +kernel

private theorem obs_126 : obsAt 126 = true := by decide +kernel

private theorem obs_127 : obsAt 127 = true := by decide +kernel

private theorem obs_128 : obsAt 128 = true := by decide +kernel

private theorem obs_129 : obsAt 129 = true := by decide +kernel

private theorem obs_130 : obsAt 130 = true := by decide +kernel

private theorem obs_131 : obsAt 131 = true := by decide +kernel

private theorem obs_132 : obsAt 132 = true := by decide +kernel

private theorem obs_133 : obsAt 133 = true := by decide +kernel

private theorem obs_134 : obsAt 134 = true := by decide +kernel

private theorem obs_135 : obsAt 135 = true := by decide +kernel

private theorem obs_136 : obsAt 136 = true := by decide +kernel

private theorem obs_137 : obsAt 137 = true := by decide +kernel

private theorem obs_138 : obsAt 138 = true := by decide +kernel

private theorem obs_139 : obsAt 139 = true := by decide +kernel

private theorem obs_140 : obsAt 140 = true := by decide +kernel

private theorem obs_141 : obsAt 141 = true := by decide +kernel

private theorem obs_142 : obsAt 142 = true := by decide +kernel

private theorem obs_143 : obsAt 143 = true := by decide +kernel

private theorem obs_144 : obsAt 144 = true := by decide +kernel

private theorem obs_145 : obsAt 145 = true := by decide +kernel

private theorem obs_146 : obsAt 146 = true := by decide +kernel

private theorem obs_147 : obsAt 147 = true := by decide +kernel

private theorem obs_148 : obsAt 148 = true := by decide +kernel

private theorem obs_149 : obsAt 149 = true := by decide +kernel

private theorem obs_150 : obsAt 150 = true := by decide +kernel

private theorem obs_151 : obsAt 151 = true := by decide +kernel

private theorem obs_152 : obsAt 152 = true := by decide +kernel

private theorem obs_153 : obsAt 153 = true := by decide +kernel

private theorem obs_154 : obsAt 154 = true := by decide +kernel

private theorem obs_155 : obsAt 155 = true := by decide +kernel

private theorem obs_156 : obsAt 156 = true := by decide +kernel

private theorem obs_157 : obsAt 157 = true := by decide +kernel

private theorem obs_158 : obsAt 158 = true := by decide +kernel

private theorem obs_159 : obsAt 159 = true := by decide +kernel

private theorem obs_160 : obsAt 160 = true := by decide +kernel

private theorem obs_161 : obsAt 161 = true := by decide +kernel

private theorem obs_162 : obsAt 162 = true := by decide +kernel

private theorem obs_163 : obsAt 163 = true := by decide +kernel

private theorem obs_164 : obsAt 164 = true := by decide +kernel

private theorem obs_165 : obsAt 165 = true := by decide +kernel

private theorem obs_166 : obsAt 166 = true := by decide +kernel

private theorem obs_167 : obsAt 167 = true := by decide +kernel

private theorem obs_168 : obsAt 168 = true := by decide +kernel

private theorem obs_169 : obsAt 169 = true := by decide +kernel

private theorem obs_170 : obsAt 170 = true := by decide +kernel

private theorem obs_171 : obsAt 171 = true := by decide +kernel

private theorem obs_172 : obsAt 172 = true := by decide +kernel

private theorem obs_173 : obsAt 173 = true := by decide +kernel

private theorem obs_174 : obsAt 174 = true := by decide +kernel

private theorem obs_175 : obsAt 175 = true := by decide +kernel

private theorem obs_176 : obsAt 176 = true := by decide +kernel

private theorem obs_177 : obsAt 177 = true := by decide +kernel

private theorem obs_178 : obsAt 178 = true := by decide +kernel

private theorem obs_179 : obsAt 179 = true := by decide +kernel

private theorem obs_180 : obsAt 180 = true := by decide +kernel

private theorem obs_181 : obsAt 181 = true := by decide +kernel

private theorem obs_182 : obsAt 182 = true := by decide +kernel

private theorem obs_183 : obsAt 183 = true := by decide +kernel

private theorem obs_184 : obsAt 184 = true := by decide +kernel

private theorem obs_185 : obsAt 185 = true := by decide +kernel

private theorem obs_186 : obsAt 186 = true := by decide +kernel

private theorem obs_187 : obsAt 187 = true := by decide +kernel

private theorem obs_188 : obsAt 188 = true := by decide +kernel

private theorem obs_189 : obsAt 189 = true := by decide +kernel

private theorem obs_190 : obsAt 190 = true := by decide +kernel

private theorem obs_191 : obsAt 191 = true := by decide +kernel

private theorem obs_192 : obsAt 192 = true := by decide +kernel

private theorem obs_193 : obsAt 193 = true := by decide +kernel

private theorem obs_194 : obsAt 194 = true := by decide +kernel

private theorem obs_195 : obsAt 195 = true := by decide +kernel

private theorem obs_196 : obsAt 196 = true := by decide +kernel

private theorem obs_197 : obsAt 197 = true := by decide +kernel

private theorem obs_198 : obsAt 198 = true := by decide +kernel

private theorem obs_199 : obsAt 199 = true := by decide +kernel

private theorem obs_200 : obsAt 200 = true := by decide +kernel

private theorem obs_201 : obsAt 201 = true := by decide +kernel

private theorem obs_202 : obsAt 202 = true := by decide +kernel

private theorem obs_203 : obsAt 203 = true := by decide +kernel

private theorem obs_204 : obsAt 204 = true := by decide +kernel

private theorem obs_205 : obsAt 205 = true := by decide +kernel

private theorem obs_206 : obsAt 206 = true := by decide +kernel

private theorem obs_207 : obsAt 207 = true := by decide +kernel

private theorem obs_208 : obsAt 208 = true := by decide +kernel

private theorem obs_209 : obsAt 209 = true := by decide +kernel

private theorem obs_210 : obsAt 210 = true := by decide +kernel

private theorem obs_211 : obsAt 211 = true := by decide +kernel

private theorem obs_212 : obsAt 212 = true := by decide +kernel

private theorem obs_213 : obsAt 213 = true := by decide +kernel

private theorem obs_214 : obsAt 214 = true := by decide +kernel

private theorem obs_215 : obsAt 215 = true := by decide +kernel

private theorem obs_216 : obsAt 216 = true := by decide +kernel

private theorem obs_217 : obsAt 217 = true := by decide +kernel

private theorem obs_218 : obsAt 218 = true := by decide +kernel

private theorem obs_219 : obsAt 219 = true := by decide +kernel

private theorem obs_220 : obsAt 220 = true := by decide +kernel

private theorem obs_221 : obsAt 221 = true := by decide +kernel

private theorem obs_222 : obsAt 222 = true := by decide +kernel

private theorem obs_223 : obsAt 223 = true := by decide +kernel

private theorem obs_224 : obsAt 224 = true := by decide +kernel

private theorem obs_225 : obsAt 225 = true := by decide +kernel

private theorem obs_226 : obsAt 226 = true := by decide +kernel

private theorem obs_227 : obsAt 227 = true := by decide +kernel

private theorem obs_228 : obsAt 228 = true := by decide +kernel

private theorem obs_229 : obsAt 229 = true := by decide +kernel

private theorem obs_230 : obsAt 230 = true := by decide +kernel

private theorem obs_231 : obsAt 231 = true := by decide +kernel

private theorem obs_232 : obsAt 232 = true := by decide +kernel

private theorem obs_233 : obsAt 233 = true := by decide +kernel

private theorem obs_234 : obsAt 234 = true := by decide +kernel

private theorem obs_235 : obsAt 235 = true := by decide +kernel

private theorem obs_236 : obsAt 236 = true := by decide +kernel

private theorem obs_237 : obsAt 237 = true := by decide +kernel

private theorem obs_238 : obsAt 238 = true := by decide +kernel

private theorem obs_239 : obsAt 239 = true := by decide +kernel

private theorem obs_240 : obsAt 240 = true := by decide +kernel

private theorem obs_241 : obsAt 241 = true := by decide +kernel

private theorem obs_242 : obsAt 242 = true := by decide +kernel

private theorem obs_243 : obsAt 243 = true := by decide +kernel

private theorem obs_244 : obsAt 244 = true := by decide +kernel

private theorem obs_245 : obsAt 245 = true := by decide +kernel

private theorem obs_246 : obsAt 246 = true := by decide +kernel

private theorem obs_247 : obsAt 247 = true := by decide +kernel

private theorem obs_248 : obsAt 248 = true := by decide +kernel

private theorem obs_249 : obsAt 249 = true := by decide +kernel

private theorem obs_250 : obsAt 250 = true := by decide +kernel

private theorem obs_251 : obsAt 251 = true := by decide +kernel

private theorem obs_252 : obsAt 252 = true := by decide +kernel

private theorem obs_253 : obsAt 253 = true := by decide +kernel

private theorem obs_254 : obsAt 254 = true := by decide +kernel

private theorem obs_255 : obsAt 255 = true := by decide +kernel

private theorem obs_256 : obsAt 256 = true := by decide +kernel

private theorem obs_257 : obsAt 257 = true := by decide +kernel

private theorem obs_258 : obsAt 258 = true := by decide +kernel

private theorem obs_259 : obsAt 259 = true := by decide +kernel

private theorem obs_260 : obsAt 260 = true := by decide +kernel

private theorem obs_261 : obsAt 261 = true := by decide +kernel

private theorem obs_262 : obsAt 262 = true := by decide +kernel

private theorem obs_263 : obsAt 263 = true := by decide +kernel

private theorem obs_264 : obsAt 264 = true := by decide +kernel

private theorem obs_265 : obsAt 265 = true := by decide +kernel

private theorem obs_266 : obsAt 266 = true := by decide +kernel

private theorem obs_267 : obsAt 267 = true := by decide +kernel

private theorem obs_268 : obsAt 268 = true := by decide +kernel

private theorem obs_269 : obsAt 269 = true := by decide +kernel

private theorem obs_270 : obsAt 270 = true := by decide +kernel

private theorem obs_271 : obsAt 271 = true := by decide +kernel

private theorem obs_272 : obsAt 272 = true := by decide +kernel

private theorem obs_273 : obsAt 273 = true := by decide +kernel

private theorem obs_274 : obsAt 274 = true := by decide +kernel

private theorem obs_275 : obsAt 275 = true := by decide +kernel

private theorem obs_276 : obsAt 276 = true := by decide +kernel

private theorem obs_277 : obsAt 277 = true := by decide +kernel

private theorem obs_278 : obsAt 278 = true := by decide +kernel

private theorem obs_279 : obsAt 279 = true := by decide +kernel

private theorem obs_280 : obsAt 280 = true := by decide +kernel

private theorem obs_281 : obsAt 281 = true := by decide +kernel

private theorem obs_282 : obsAt 282 = true := by decide +kernel

private theorem obs_283 : obsAt 283 = true := by decide +kernel

private theorem obs_284 : obsAt 284 = true := by decide +kernel

private theorem obs_285 : obsAt 285 = true := by decide +kernel

private theorem obs_286 : obsAt 286 = true := by decide +kernel

private theorem obs_287 : obsAt 287 = true := by decide +kernel

private theorem obs_288 : obsAt 288 = true := by decide +kernel

private theorem obs_289 : obsAt 289 = true := by decide +kernel

private theorem obs_290 : obsAt 290 = true := by decide +kernel

private theorem obs_291 : obsAt 291 = true := by decide +kernel

private theorem obs_292 : obsAt 292 = true := by decide +kernel

private theorem obs_293 : obsAt 293 = true := by decide +kernel

private theorem obs_294 : obsAt 294 = true := by decide +kernel

private theorem all_obs (i : Fin 295) : obsAt i.val = true := by
  fin_cases i
  · exact obs_000
  · exact obs_001
  · exact obs_002
  · exact obs_003
  · exact obs_004
  · exact obs_005
  · exact obs_006
  · exact obs_007
  · exact obs_008
  · exact obs_009
  · exact obs_010
  · exact obs_011
  · exact obs_012
  · exact obs_013
  · exact obs_014
  · exact obs_015
  · exact obs_016
  · exact obs_017
  · exact obs_018
  · exact obs_019
  · exact obs_020
  · exact obs_021
  · exact obs_022
  · exact obs_023
  · exact obs_024
  · exact obs_025
  · exact obs_026
  · exact obs_027
  · exact obs_028
  · exact obs_029
  · exact obs_030
  · exact obs_031
  · exact obs_032
  · exact obs_033
  · exact obs_034
  · exact obs_035
  · exact obs_036
  · exact obs_037
  · exact obs_038
  · exact obs_039
  · exact obs_040
  · exact obs_041
  · exact obs_042
  · exact obs_043
  · exact obs_044
  · exact obs_045
  · exact obs_046
  · exact obs_047
  · exact obs_048
  · exact obs_049
  · exact obs_050
  · exact obs_051
  · exact obs_052
  · exact obs_053
  · exact obs_054
  · exact obs_055
  · exact obs_056
  · exact obs_057
  · exact obs_058
  · exact obs_059
  · exact obs_060
  · exact obs_061
  · exact obs_062
  · exact obs_063
  · exact obs_064
  · exact obs_065
  · exact obs_066
  · exact obs_067
  · exact obs_068
  · exact obs_069
  · exact obs_070
  · exact obs_071
  · exact obs_072
  · exact obs_073
  · exact obs_074
  · exact obs_075
  · exact obs_076
  · exact obs_077
  · exact obs_078
  · exact obs_079
  · exact obs_080
  · exact obs_081
  · exact obs_082
  · exact obs_083
  · exact obs_084
  · exact obs_085
  · exact obs_086
  · exact obs_087
  · exact obs_088
  · exact obs_089
  · exact obs_090
  · exact obs_091
  · exact obs_092
  · exact obs_093
  · exact obs_094
  · exact obs_095
  · exact obs_096
  · exact obs_097
  · exact obs_098
  · exact obs_099
  · exact obs_100
  · exact obs_101
  · exact obs_102
  · exact obs_103
  · exact obs_104
  · exact obs_105
  · exact obs_106
  · exact obs_107
  · exact obs_108
  · exact obs_109
  · exact obs_110
  · exact obs_111
  · exact obs_112
  · exact obs_113
  · exact obs_114
  · exact obs_115
  · exact obs_116
  · exact obs_117
  · exact obs_118
  · exact obs_119
  · exact obs_120
  · exact obs_121
  · exact obs_122
  · exact obs_123
  · exact obs_124
  · exact obs_125
  · exact obs_126
  · exact obs_127
  · exact obs_128
  · exact obs_129
  · exact obs_130
  · exact obs_131
  · exact obs_132
  · exact obs_133
  · exact obs_134
  · exact obs_135
  · exact obs_136
  · exact obs_137
  · exact obs_138
  · exact obs_139
  · exact obs_140
  · exact obs_141
  · exact obs_142
  · exact obs_143
  · exact obs_144
  · exact obs_145
  · exact obs_146
  · exact obs_147
  · exact obs_148
  · exact obs_149
  · exact obs_150
  · exact obs_151
  · exact obs_152
  · exact obs_153
  · exact obs_154
  · exact obs_155
  · exact obs_156
  · exact obs_157
  · exact obs_158
  · exact obs_159
  · exact obs_160
  · exact obs_161
  · exact obs_162
  · exact obs_163
  · exact obs_164
  · exact obs_165
  · exact obs_166
  · exact obs_167
  · exact obs_168
  · exact obs_169
  · exact obs_170
  · exact obs_171
  · exact obs_172
  · exact obs_173
  · exact obs_174
  · exact obs_175
  · exact obs_176
  · exact obs_177
  · exact obs_178
  · exact obs_179
  · exact obs_180
  · exact obs_181
  · exact obs_182
  · exact obs_183
  · exact obs_184
  · exact obs_185
  · exact obs_186
  · exact obs_187
  · exact obs_188
  · exact obs_189
  · exact obs_190
  · exact obs_191
  · exact obs_192
  · exact obs_193
  · exact obs_194
  · exact obs_195
  · exact obs_196
  · exact obs_197
  · exact obs_198
  · exact obs_199
  · exact obs_200
  · exact obs_201
  · exact obs_202
  · exact obs_203
  · exact obs_204
  · exact obs_205
  · exact obs_206
  · exact obs_207
  · exact obs_208
  · exact obs_209
  · exact obs_210
  · exact obs_211
  · exact obs_212
  · exact obs_213
  · exact obs_214
  · exact obs_215
  · exact obs_216
  · exact obs_217
  · exact obs_218
  · exact obs_219
  · exact obs_220
  · exact obs_221
  · exact obs_222
  · exact obs_223
  · exact obs_224
  · exact obs_225
  · exact obs_226
  · exact obs_227
  · exact obs_228
  · exact obs_229
  · exact obs_230
  · exact obs_231
  · exact obs_232
  · exact obs_233
  · exact obs_234
  · exact obs_235
  · exact obs_236
  · exact obs_237
  · exact obs_238
  · exact obs_239
  · exact obs_240
  · exact obs_241
  · exact obs_242
  · exact obs_243
  · exact obs_244
  · exact obs_245
  · exact obs_246
  · exact obs_247
  · exact obs_248
  · exact obs_249
  · exact obs_250
  · exact obs_251
  · exact obs_252
  · exact obs_253
  · exact obs_254
  · exact obs_255
  · exact obs_256
  · exact obs_257
  · exact obs_258
  · exact obs_259
  · exact obs_260
  · exact obs_261
  · exact obs_262
  · exact obs_263
  · exact obs_264
  · exact obs_265
  · exact obs_266
  · exact obs_267
  · exact obs_268
  · exact obs_269
  · exact obs_270
  · exact obs_271
  · exact obs_272
  · exact obs_273
  · exact obs_274
  · exact obs_275
  · exact obs_276
  · exact obs_277
  · exact obs_278
  · exact obs_279
  · exact obs_280
  · exact obs_281
  · exact obs_282
  · exact obs_283
  · exact obs_284
  · exact obs_285
  · exact obs_286
  · exact obs_287
  · exact obs_288
  · exact obs_289
  · exact obs_290
  · exact obs_291
  · exact obs_292
  · exact obs_293
  · exact obs_294

theorem mem_tail_of_succ {α : Type*} : ∀ (l : List α) (j : ℕ) (h : j + 1 < l.length),
    l[j + 1] ∈ l.tail
  | [], _, h => by simp at h
  | _ :: l, j, h => by simp

theorem parentCylinder_of_mod {B : ℕ} (h2 : B % 4096 = 1370)
    (h3 : B % 3 ^ 46 = 4420194274843909107949) : ParentCylinder cs B := by
  intro p hp
  change p ∈ [(4096,1370),(3^46,4420194274843909107949)] at hp
  rw [List.mem_cons, List.mem_singleton] at hp
  rcases hp with rfl | rfl
  · show B % 4096 = 1370 % 4096
    rw [h2]
  · show B % 3 ^ 46 = 4420194274843909107949 % 3 ^ 46
    exact h3.trans (by norm_num)

/-- Every non-row-0 ray of the paper table is obstructed on `C_2`. -/
theorem tail_obstructed : paperRequests.tail.all obstructed = true :=
  tail_obstructed_of_all all_obs

/-- (c) of lean-f3d158c82c5d: `cofinalTest` is false on every paper row other than row 0. -/
theorem cofinalTest_row_ne_zero : ∀ r ∈ paperRequests.tail,
    cofinalTest [r] [(4096,1370),(3^46,4420194274843909107949)] = false :=
  fun _ hr => cofinalTest_single (List.all_eq_true.mp tail_obstructed _ hr)

/-- Index form: every row `i ≠ 0` of `paperRequests`. -/
theorem cofinalTest_index (i : ℕ) (hi : i < paperRequests.length) (h0 : i ≠ 0) :
    cofinalTest [paperRequests[i]] [(4096,1370),(3^46,4420194274843909107949)] = false := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  exact cofinalTest_row_ne_zero _ (mem_tail_of_succ _ j hi)

/-- The whole non-row-0 table at once. -/
theorem cofinalTest_tail :
    cofinalTest paperRequests.tail [(4096,1370),(3^46,4420194274843909107949)] = false :=
  cofinalTest_false_of_all tail_obstructed

/-- Stronger: no parent in `C_2` is requested by any non-row-0 ray, for any fuel. -/
theorem sparse_tail_false (fuel : ℕ → ℕ) (c : ℕ)
    (hc : ParentCylinder [(4096,1370),(3^46,4420194274843909107949)] c) :
    sparse fuel paperRequests.tail c = false :=
  sparse_false_of_all tail_obstructed fuel hc

/-- Hence the non-row-0 sparse parents in `C_2` are not cofinal (indeed there are none). -/
theorem not_cofinal_tail : ¬ CofinalParents (fun c =>
    ParentCylinder [(4096,1370),(3^46,4420194274843909107949)] c ∧
      sparse (fun n => n.log2 + 1) paperRequests.tail c = true) := by
  intro h
  obtain ⟨c, _, hc, hs⟩ := h 0
  rw [sparse_tail_false _ c hc] at hs
  exact absurd hs (by decide)

/-- Row-0 isolation: on `C_2`, membership in `S` is exactly liveness on row 0. -/
theorem S_iff_row0_on_C2 (c : ℕ)
    (hc : ParentCylinder [(4096,1370),(3^46,4420194274843909107949)] c) :
    S c ↔ liveRay Nat.size row0 c = true := by
  have e : paperRequests = row0 :: paperRequests.tail := rfl
  have ht := sparse_tail_false Nat.size c hc
  unfold S sparse at *
  rw [e, List.any_cons, ht, Bool.or_false]

/-- The same, with the hypotheses of `C2LowerArm.forward_false_of_residual4`. -/
theorem S_iff_row0_of_mod (B : ℕ) (h2 : B % 4096 = 1370)
    (h3 : B % 3 ^ 46 = 4420194274843909107949) :
    S B ↔ liveRay Nat.size row0 B = true :=
  S_iff_row0_on_C2 B (parentCylinder_of_mod h2 h3)

#print axioms cofinalTest_row_ne_zero
#print axioms cofinalTest_index
#print axioms cofinalTest_tail
#print axioms sparse_tail_false
#print axioms not_cofinal_tail
#print axioms S_iff_row0_of_mod

end CollatzConjecture.C2RowZeroIsolation
