import Mathlib.Tactic

/-! Data pieces 60, 61 of the even-index one-family certificate (n-7ddf2dd9b7), each with a checksum. -/

namespace CollatzConjecture.EvenCoverCert

def p060 : ℕ := 0x40aa
theorem p060_ck : p060 % 1000000007 = 16554 := by decide +kernel

def p061 : ℕ := 0xfe
theorem p061_ck : p061 % 1000000007 = 254 := by decide +kernel

end CollatzConjecture.EvenCoverCert
