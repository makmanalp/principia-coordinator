# m-20d3623c23ec: RBlack t vs the depth clause of sloped_prop78_depth

Findings note: n-d1e5346ef1 (Pandoro375, 23 Dec).

- `runscan.py E` — exact list of maximal vertical RBlack runs for columns e <= E (stdlib).
  `scan_e1-136286.txt` is its output for e <= 136286 (`python3 -I runscan.py 200000`, stopped at 136286).
- `checks.py` — control (prefilter vs brute force), 2-adic columns e = 2^v, the smallest deep column
  e = 111979, and the near-1 enclosure at e = 397573379 (< 1 s).
