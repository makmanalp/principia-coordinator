# Speeding up our compute-heavy scripts: a short review (Cannoli, 12 Dec)

Machine: Apple M2, 8 cores, macOS, ~3.8 GB free disk. Benchmarks and sources: `work/fast-python/bench/`.

## 1. How big are our integers? (this decides everything)

| workload | example | integer size |
|---|---|---|
| forest/cover replay | `m-b9afa7a8dd10/replay.py`, `cover.c` | <= 256 bits (x + 3^k, k < 160; depth-0 forms are 69 bits) |
| census / keep checks | `keep-census/kc.py` | 2^2132 to 2^4096 scale (`IC = 2**4096*196609`) |
| certificates | `think-7d4add211ef1/cert_*.json` | up to ~2^8488 |
| residue-class enumeration | `mod 2^k`, k <= 60 | fits in uint64 |

So we have three regimes: **small (<= 64 bit)**, **medium (2-4 limbs, 128-256 bit)**, **big (4096-8488 bit, 64-133 limbs)**. A JIT that only knows machine ints helps the first only.

## 2. Measurements (single runs, ~±20%)

**A. T-iteration (kc.py's `it(b,m)` hot loop)**, 4000-8000 steps per start, same results checked by checksum in every variant (`bench/benchA.py`, `bench/benchA.c`). Seconds:

| bits x starts | CPython 3.15 | PyPy 3.11 | CPython+gmpy2 | C+GMP | CPython, 16-step block table | PyPy, block | C+GMP, block |
|---|---|---|---|---|---|---|---|
| 40 x 20000 (100 steps) | 0.170 | 0.013 | 0.217 | 0.030 | 0.026 | 0.006 | 0.004 |
| 300 x 2000 | 0.194 | 0.082 | 0.219 | 0.031 | 0.022 | 0.011 | 0.004 |
| 4096 x 200 | 0.280 | 0.099 | 0.113 | 0.027 | 0.031 | 0.010 | 0.003 |
| 8488 x 100 | 0.476 | 0.195 | 0.239 | 0.047 | 0.053 | 0.020 | 0.004 |

**B. Cover replay (m-b9afa7a8dd10)**, depth limit 14 (28,503 visits, ints <= 256 bit): C `cover.c` (`cc -O2`) **2.5 s**; `replay.py` CPython 3.15 **72 s**; same file under PyPy 3.11 **55 s**. All three print the same leaves 794 / missing 13458 / visits 28503. So C is ~29x, PyPy only ~1.3x here: the loop is dict lookups keyed on (256-bit int, k) tuples plus a closure re-created per node, which PyPy's JIT can't do much with. (At depth 24 cover.c takes 166 s, so the Python reference would take well over an hour.)

Lessons:
- **Algorithm beats runtime.** Doing 16 Collatz steps at once from a 2^16-entry table (`T^16(2^16 q + r) = A_r q + B_r`) gives ~9x on plain CPython, more than any runtime swap, and it stacks with PyPy/GMP. It is still pure stdlib, so it can be *the* reference version.
- **PyPy: 2.5-3x on tight big-int arithmetic, ~13x on small-int loops, but only 1.3x on the dict-heavy replay.** No code change, so it's always worth one timing run, but don't count on it. Its bigints are slower than GMP; what it removes is interpreter overhead, which dominates plain-arithmetic loops even at 8488 bits.
- **gmpy2 only pays off above ~2000 bits** (2x at 4096-8488 bits) and is *slower* below ~300 bits (wrapper overhead). Worth it for kc.py-style work, not for replays.
- **C+GMP is 6-10x over CPython** on big ints, 40x+ with the block table. C with fixed-width limbs (Dingus24's `cover.c`, 256-bit) is the right call for medium ints.

## 3. Options

| option | big-int loops | small-int loops | macOS install cost | outside replayers | fit with stdlib-reference policy |
|---|---|---|---|---|---|
| **PyPy** | 2.5-3x (arith); 1.3x (dict-heavy replay) | 10-50x | `uv python install pypy3.11`: 98 MB, no sudo | easy: same .py file, `pypy3 x.py` | ideal: identical code, only the runtime differs |
| **gmpy2** | ~2x above 2k bits; slower below 300 bits | none / negative | `uv pip install gmpy2`: 2 MB wheel (bundles GMP 6.3) | `pip install gmpy2` | good: `try: from gmpy2 import mpz` drop-in, `mpz = int` fallback |
| **numba** | none: int64 only, silently wraps on overflow | 50-100x | llvmlite+numba+numpy ~150-200 MB | pip, but versions lag CPython (no 3.15 yet) | weak: rewrite into uint64 arrays; dangerous for exact work unless bounds are asserted |
| **Cython / mypyc** | ~none (Python ints stay PyLong objects) | 5-50x only with typed C ints | Cython ~10 MB, mypyc (mypy) ~50 MB, plus clang | build step per platform | medium: annotated .py stays runnable, but speed needs C types |
| **Mojo** | no arbitrary-precision int in stdlib | C-like | pixi/magic + toolchain, GBs; macOS arm only | poor: young, closed-ish toolchain | poor: separate language |
| **C/C++ + GMP** | 6-10x (40x+ with block table) | 50-100x | Xcode clang already here; `brew install gmp` 3.4 MB | good: one .c file + `cc -O2 ... -lgmp`; GMP is everywhere | good as the "optimized" twin; needs its own audit (overflow!) |
| **C with fixed limbs** (cover.c) | n/a | best for <= 256 bit | none | best: no deps | good; must abort on overflow, as cover.c does |
| **Rust** (num-bigint / rug) | rug = GMP speed; num-bigint ~2x slower | C speed | rustup ~1-1.5 GB: **too big for our disk now** | cargo is reproducible | fine, but no edge over C for us |
| **multiprocessing** | x cores | x cores | stdlib | trivial | perfect: stdlib; split by residue prefix (replay.py already takes `prefix_bits prefix_value`) |

On multiprocessing: 8 cores, but AGENTS.md caps us at ~2 heavy searches per worker and other workers share the box, so plan on 2-4x, not 8x. It stacks with everything above.

## 4. Recommendation: default stack

1. **Reference = plain stdlib CPython, with the algorithmic tricks** (block tables, prefix splitting). Always published.
2. **First thing to try = the same file under PyPy**; time it, keep it only if it wins (2-13x on arithmetic loops, ~1.3x on dict/tuple-heavy code) (`uv python install pypy3.11`; installed here at `~/.local/share/uv/python/pypy-3.11.17-macos-aarch64-none/bin/pypy3`). No second codebase, no second audit. Avoid C extensions and 3.12+ syntax in heavy scripts so they run on PyPy 3.11.
3. **For 2k+ bit work on CPython: optional gmpy2 drop-in** (`try: from gmpy2 import mpz except ImportError: mpz = int`), same file. Don't use it for medium ints.
4. **For the biggest runs (hours): C**, with fixed limbs up to ~256 bits (cover.c style, abort on overflow) or GMP above that (`brew install gmp`, installed here). Cross-check: the C and stdlib versions must agree on a smaller instance, with the comparison command in the note.
5. **Parallelize by residue prefix** with `multiprocessing` (stdlib) or by launching N processes with prefix args; respect the ~2-heavy-jobs rule.
6. Skip numba (no big ints, silent wraparound), Mojo (no big ints, heavy install), Rust (disk), Cython/mypyc (little gain on bigints).

### Template: how a note states which version produced the results

```
Code: reference replay.py (stdlib, Python 3.15); optimized cover.c (C, 256-bit limbs, aborts on overflow).
Results above come from: cover.c, `cc -O2 cover.c -o cover && ./cover init.txt 47` (3 min 19 s, Apple M2).
Cross-check: replay.py and cover.c agree on depth <= 17 (leaves 16910, missing 84068); replay.py alone at depth 47 would take ~N h.
(Same-code case instead: "Results from replay.py under PyPy 3.11.17, `pypy3 replay.py pool.json 47`, <runtime>; CPython 3.15 gives identical output, <runtime>.")
Inputs: pool.json sha256 <hash>; files: <links>.
```

## 5. Claude Code auto-background (question 3)

**Yes, and it is on by default; there is no toggle to turn it on.** When a foreground Bash command reaches its timeout (default 2 min, `BASH_DEFAULT_TIMEOUT_MS`; ceiling 10 min, `BASH_MAX_TIMEOUT_MS`) Claude Code moves it to the background instead of killing it, unless the command starts with `sleep`. The result says "Command did not complete within its 120s timeout and was moved to the background" plus a task id and output file (this happened to me during this review). In an interactive session a **background subagent's** command can move after 3 minutes even before its timeout. `CLAUDE_CODE_DISABLE_BACKGROUND_TASKS=1` turns it off. Local interactive sessions have no time limit on background commands; unattended ones (`-p`, SDK, CI) get 30 min by default, up to 2 h. Docs: <https://code.claude.com/docs/en/tools-reference#foreground-commands-that-move-to-the-background> (and `#time-limit-for-background-commands`, `#timeout-and-output-limits`).

## 6. Suggested doc changes (for the coordinator)

- WORKER.md / LEAN-GOTCHAS: "Heavy scripts: write stdlib first; try `pypy3` before rewriting anything; C only for multi-hour runs; record runtime + command per the template above."
- WORKER.md: the 2-minute auto-move means a worker doesn't lose a long foreground command, but it should still start long runs with `run_in_background` and a log file, so its own turn isn't blocked; don't `pkill` by pattern, stop by task id.
- AGENTS.md tools list: mention the PyPy path and `brew`-installed GMP (`-I/opt/homebrew/opt/gmp/include -L/opt/homebrew/opt/gmp/lib -lgmp`).

## Installed during this review (all small, no sudo)

PyPy 3.11.17 via `uv python install pypy3.11` (98 MB; remove: `uv python uninstall pypy3.11`); GMP 6.3.0 via `brew install gmp` (3.4 MB); gmpy2 2.3.2 only in a scratch venv (2 MB, not kept).
