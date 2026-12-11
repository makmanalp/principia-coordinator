theorem B_sixteen (t : ℕ) :
    shortcutStep^[16] (126316090 + 113246208 * t) = 1405097 + 1259712 * t := by
  have h0 : shortcutStep (126316090 + 113246208 * t) = 63158045 + 56623104 * t := by
    rw [step_even (by omega)]; omega
  have h1 : shortcutStep (63158045 + 56623104 * t) = 94737068 + 84934656 * t := by
    rw [step_odd (by omega)]; omega
  have h2 : shortcutStep (94737068 + 84934656 * t) = 47368534 + 42467328 * t := by
    rw [step_even (by omega)]; omega
  have h3 : shortcutStep (47368534 + 42467328 * t) = 23684267 + 21233664 * t := by
    rw [step_even (by omega)]; omega
  have h4 : shortcutStep (23684267 + 21233664 * t) = 35526401 + 31850496 * t := by
    rw [step_odd (by omega)]; omega
  have h5 : shortcutStep (35526401 + 31850496 * t) = 53289602 + 47775744 * t := by
    rw [step_odd (by omega)]; omega
  have h6 : shortcutStep (53289602 + 47775744 * t) = 26644801 + 23887872 * t := by
    rw [step_even (by omega)]; omega
  have h7 : shortcutStep (26644801 + 23887872 * t) = 39967202 + 35831808 * t := by
    rw [step_odd (by omega)]; omega
  have h8 : shortcutStep (39967202 + 35831808 * t) = 19983601 + 17915904 * t := by
    rw [step_even (by omega)]; omega
  have h9 : shortcutStep (19983601 + 17915904 * t) = 29975402 + 26873856 * t := by
    rw [step_odd (by omega)]; omega
  have h10 : shortcutStep (29975402 + 26873856 * t) = 14987701 + 13436928 * t := by
    rw [step_even (by omega)]; omega
  have h11 : shortcutStep (14987701 + 13436928 * t) = 22481552 + 20155392 * t := by
    rw [step_odd (by omega)]; omega
  have h12 : shortcutStep (22481552 + 20155392 * t) = 11240776 + 10077696 * t := by
    rw [step_even (by omega)]; omega
  have h13 : shortcutStep (11240776 + 10077696 * t) = 5620388 + 5038848 * t := by
    rw [step_even (by omega)]; omega
  have h14 : shortcutStep (5620388 + 5038848 * t) = 2810194 + 2519424 * t := by
    rw [step_even (by omega)]; omega
  have h15 : shortcutStep (2810194 + 2519424 * t) = 1405097 + 1259712 * t := by
    rw [step_even (by omega)]; omega
  rw [Function.iterate_succ_apply, h0, Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_succ_apply, h15, Function.iterate_zero_apply]

theorem n_five (t : ℕ) :
    shortcutStep^[5] (555099 + 497664 * t) = 1405097 + 1259712 * t := by
  have h0 : shortcutStep (555099 + 497664 * t) = 832649 + 746496 * t := by
    rw [step_odd (by omega)]; omega
  have h1 : shortcutStep (832649 + 746496 * t) = 1248974 + 1119744 * t := by
    rw [step_odd (by omega)]; omega
  have h2 : shortcutStep (1248974 + 1119744 * t) = 624487 + 559872 * t := by
    rw [step_even (by omega)]; omega
  have h3 : shortcutStep (624487 + 559872 * t) = 936731 + 839808 * t := by
    rw [step_odd (by omega)]; omega
  have h4 : shortcutStep (936731 + 839808 * t) = 1405097 + 1259712 * t := by
    rw [step_odd (by omega)]; omega
  rw [Function.iterate_succ_apply, h0, Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_zero_apply]

theorem nine_B_twenty (t : ℕ) :
    shortcutStep^[20] (1136844809 + 1019215872 * t) = 790367 + 708588 * t := by
  have h0 : shortcutStep (1136844809 + 1019215872 * t) = 1705267214 + 1528823808 * t := by
    rw [step_odd (by omega)]; omega
  have h1 : shortcutStep (1705267214 + 1528823808 * t) = 852633607 + 764411904 * t := by
    rw [step_even (by omega)]; omega
  have h2 : shortcutStep (852633607 + 764411904 * t) = 1278950411 + 1146617856 * t := by
    rw [step_odd (by omega)]; omega
  have h3 : shortcutStep (1278950411 + 1146617856 * t) = 1918425617 + 1719926784 * t := by
    rw [step_odd (by omega)]; omega
  have h4 : shortcutStep (1918425617 + 1719926784 * t) = 2877638426 + 2579890176 * t := by
    rw [step_odd (by omega)]; omega
  have h5 : shortcutStep (2877638426 + 2579890176 * t) = 1438819213 + 1289945088 * t := by
    rw [step_even (by omega)]; omega
  have h6 : shortcutStep (1438819213 + 1289945088 * t) = 2158228820 + 1934917632 * t := by
    rw [step_odd (by omega)]; omega
  have h7 : shortcutStep (2158228820 + 1934917632 * t) = 1079114410 + 967458816 * t := by
    rw [step_even (by omega)]; omega
  have h8 : shortcutStep (1079114410 + 967458816 * t) = 539557205 + 483729408 * t := by
    rw [step_even (by omega)]; omega
  have h9 : shortcutStep (539557205 + 483729408 * t) = 809335808 + 725594112 * t := by
    rw [step_odd (by omega)]; omega
  have h10 : shortcutStep (809335808 + 725594112 * t) = 404667904 + 362797056 * t := by
    rw [step_even (by omega)]; omega
  have h11 : shortcutStep (404667904 + 362797056 * t) = 202333952 + 181398528 * t := by
    rw [step_even (by omega)]; omega
  have h12 : shortcutStep (202333952 + 181398528 * t) = 101166976 + 90699264 * t := by
    rw [step_even (by omega)]; omega
  have h13 : shortcutStep (101166976 + 90699264 * t) = 50583488 + 45349632 * t := by
    rw [step_even (by omega)]; omega
  have h14 : shortcutStep (50583488 + 45349632 * t) = 25291744 + 22674816 * t := by
    rw [step_even (by omega)]; omega
  have h15 : shortcutStep (25291744 + 22674816 * t) = 12645872 + 11337408 * t := by
    rw [step_even (by omega)]; omega
  have h16 : shortcutStep (12645872 + 11337408 * t) = 6322936 + 5668704 * t := by
    rw [step_even (by omega)]; omega
  have h17 : shortcutStep (6322936 + 5668704 * t) = 3161468 + 2834352 * t := by
    rw [step_even (by omega)]; omega
  have h18 : shortcutStep (3161468 + 2834352 * t) = 1580734 + 1417176 * t := by
    rw [step_even (by omega)]; omega
  have h19 : shortcutStep (1580734 + 1417176 * t) = 790367 + 708588 * t := by
    rw [step_even (by omega)]; omega
  rw [Function.iterate_succ_apply, h0, Function.iterate_succ_apply, h1, Function.iterate_succ_apply, h2, Function.iterate_succ_apply, h3, Function.iterate_succ_apply, h4, Function.iterate_succ_apply, h5, Function.iterate_succ_apply, h6, Function.iterate_succ_apply, h7, Function.iterate_succ_apply, h8, Function.iterate_succ_apply, h9, Function.iterate_succ_apply, h10, Function.iterate_succ_apply, h11, Function.iterate_succ_apply, h12, Function.iterate_succ_apply, h13, Function.iterate_succ_apply, h14, Function.iterate_succ_apply, h15, Function.iterate_succ_apply, h16, Function.iterate_succ_apply, h17, Function.iterate_succ_apply, h18, Function.iterate_succ_apply, h19, Function.iterate_zero_apply]

theorem y_one (t : ℕ) :
    shortcutStep^[1] (526911 + 472392 * t) = 790367 + 708588 * t := by
  have h0 : shortcutStep (526911 + 472392 * t) = 790367 + 708588 * t := by
    rw [step_odd (by omega)]; omega
  rw [Function.iterate_succ_apply, h0, Function.iterate_zero_apply]
