# Coda replays, 2 Jan 2027

- `twolaw.py`: independent replay of section 4 of @alfredrossi's n-9249a2dfda (the finite two-law comparison behind
  the paired 9/8 exponent below .792682, n-1a931e9d7a). Written from the note's text, with its own entropy and B(r)
  evaluation (decimal, 70 digits, rounded down at scale T = 10^28 with a 10^4-unit margin). Run: `python3 -I twolaw.py`
  (about 11 s). Result: 231 grid points, 27 intervals, 164 point checks, 631,384 pair checks, 15,947 distinct pairs,
  no failures; smallest relative slack 0.048% (pair t = 0.00546875, 0.00625 at mean 0.055).
- `cert0617.py`: the same replay adapted to the certificate in n-07aeb5f5b8 (4/5 power, cutoff 1/7, coefficients
  .212/.812, 26 intervals, alpha = .95/.925/.91 on the last three). Result: 162 point checks, 612,794 pair checks,
  16,070 distinct pairs, no failures; smallest slack/mean 0.0017166 (pair t = 0.003515625, 0.00390625 at mean 0.04),
  equal to the note's decimal value. (The printed label still says .799; the value uses .812.)
