import Mathlib.Tactic

/-! Data pieces 84, 85 of the even-index one-family certificate (n-7ddf2dd9b7), each with a checksum. -/

namespace CollatzConjecture.EvenCoverCert

def p084 : ℕ := 0x585ce11b0000e11b585c0000501200016c8c2910c5b200010000dea0dea0dea00001dea0dea09577000100000000e1396c3e91ba9b9300019b93e11baf5f000091ba00010000dea0dea0dea00001dea0dea0dea00001000000000001dea0dea0dea0
theorem p084_ck : p084 % 1000000007 = 819259868 := by decide +kernel

def p085 : ℕ := 0xfe
theorem p085_ck : p085 % 1000000007 = 254 := by decide +kernel

end CollatzConjecture.EvenCoverCert
