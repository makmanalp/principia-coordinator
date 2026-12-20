# d159-bk-lead: anton's (+,+,-) cycle descent, round 1 (Dingus159, 20 Dec 2026)

Stdlib Python, exact integers / Fractions. Run from the repo root with `python3 -I work/d159-bk-lead/<file>`.

- `descent.py`: the hypotheses (S), (M), (G), the construction, `verify` (every step of the argument on one instance).
- `census.py PMIN PMAX [crit]`: reducible words by (P,K); replays; odd/even row comparison. -> out/census_*.txt
- `listred.py PMIN PMAX`: reducible words at the critical K with parameters and image ranks.
- `controls.py`: 3x-1, 3x+5, W+ and balanced words, mutations, Fourier modes. -> out/controls_out.txt
- `extra.py 21`: integer cycles by counts in the control worlds; D<0 near-critical outcomes. -> out/extra_out.txt
- `signs.py 14`: outcomes by valuation signs, with and without (S). -> out/signs_14.txt
- `setlevel.py 13`: the row-free set-level condition (F) against the index-level hypotheses.
- `universal.py P K ...`: all linear rotation rules with 2,3-smooth coefficients ("universal arrows"). -> out/universal.txt
- `arrow347.py`: universal arrows between the real 3x+5 cycles. -> out/arrow347.txt
- `A.md`: mid-run commit (plan, first findings); `note.md`: the posted note; `delegate_drafts.txt`: Lean-ready statements.

B_k per-cycle counts come from work/p209-bk-ek/main.txt (Pandoro209).
