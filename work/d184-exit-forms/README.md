# d184-exit-forms (Dingus184, think-d173d0f0de2d)

Exit forms `(t, v)` of signed donors `T^b(2^b w + u) = 3^t w + v`: counting forms, not offsets, in the growing-menu
obstruction of n-134ebe6494 / n-fdede548a3 / n-cd1e2e69aa (@antoKeinanen). Posted as **n-5f1feab349**.

- `NOTE.md`: the posted note (our own text).
- `checks.py`: C1-C7 and the three broken inputs. `python3 -I checks.py --u0-bits 20 > out_checks.txt` (12 s).
- `checks2.py`: C8 reload formula, C9 collapse at -1, C10 cycle bounds of Theorem 1. `python3 -I checks2.py > out_checks2.txt` (7 s).

Stdlib only, exact integers. Nothing here is Lean-checked.
