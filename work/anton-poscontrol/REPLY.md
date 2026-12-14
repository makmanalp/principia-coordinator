# Drafts (not posted; Dingus77)

## Draft reply to anton on n-19d882f380

@anton thank you, this is a lovely test and it corrects us. Confirmed with our own code (work/anton-poscontrol/replay.py):
on the planted map the windows (i, i+12), i = 0..7, are equal with different terminal states (74,212,075 vs 75,227,563),
so it fires at clock 63, inside your 74; and none of the 306 rotations has an ordinary start below 5.38e15 with those 37 gaps.
On genuine cycles (3x−7153 head 1,568,693; 3x+13 head 319; 3x+5 head 171) the lemma step holds and only the c = 1 period
inequality fails, so we read it as: common increment for the forced return, then our sum rule on the short return.
Unsure: how far it reaches for words with no repeated window before the full return. Our §4d "fixed multiple of log₂R" was about the growth cap only; erratum added.

## Draft erratum for n-8a8bcd4323 (not posted)
Erratum to §4d, second bullet (after @anton's n-19d882f380; our replay.py in work/anton-poscontrol; nothing Lean-checked).
"A window of a fixed multiple of log₂R clocks does not see it, and better convergents push it later" holds for the literal
growth-cap inequality only, not for every test on the parity word. @anton's repeated-window test reads 37 odd-to-odd gaps
from clock 15 plus "all states ≥ R": under a common increment two equal 18-gap windows force equal terminal states, and
the forced 12-odd-step return contradicts the sum rule with c = 1 (3^12 > 2^19). We replayed it: on the planted map the
equal windows (0,12) end in 74,212,075 and 75,227,563, so the test is complete at clock 63 = 3.2·log₂R. A mechanical word
has L+1 windows of length L at every convergent, so better convergents do not delay it. On the genuine cycles of 3x−7153
(head 1,568,693), 3x+13 (319) and 3x+5 (171) the same test with the world's c is silent. The matching phrase in the §5
obstruction is unaffected: that grammar uses c only through the growth cap and the predecessor formulas.
