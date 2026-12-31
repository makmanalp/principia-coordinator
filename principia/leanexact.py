"""principia lean exact: exact Lean dependencies of ledger declarations, from a local Lean install (backlog #411).

  lean exact scan <path|stem>...        safety scan of ledger files and their import closure (nothing compiled)
  lean exact check <file.lean>          check OUR file against the built ledger, sandboxed, build read-only (leancheck.py)
      --timeout SECS (default 600)  --max-footprint-gb G  --lines N (messages shown)
  lean exact sandbox-test               prove the sandbox profile: network and outside writes must fail
  lean exact build <path|stem>... [--max-files N] [--jobs N] [--mem-gb G]   scan, copy, compile (sandboxed) and extract
      --from-snapshot [PATH]   texts from anton's ledger snapshot clone (read as data; no lake, nothing run there);
                              named targets also read the live ledger for modules the clone lacks or predates
      --all | --sample N [--seed S]   every snapshot module, or N random passing ones with their closures
      --timeout SECS                  kill a module's compile after SECS (default 900); its users are skipped
      --max-footprint-gb G            kill a compile whose private footprint passes G GiB (default 12, 0 = none); its
                                      users are skipped, the rest of the build goes on
      --exclude GLOB                  (repeatable) skip matching module names, and their users
      --stub GLOB                     (repeatable) compile matching modules with every theorem/lemma proof replaced by
                                      sorry (a local copy; statements and defs untouched). The graph marks them
                                      proof_stubbed and their users depends_on_stub: NOT a clean build
  lean exact --slow [--top N]           the slowest compiled modules (secs, footprint, lines, costly tactics)
  lean exact show                       what the exact graph cache holds

The graph lands in the lean cache dir as deps-exact.json; `lean deps --exact ...` queries it and
`lean deps --exact --vs-text` compares it with the source-level graph.

Safety (user conditions, 21 Dec). Ledger files are other people's code:
  * every file is scanned first; a file with any construct that can run code at elaboration time (`#eval`, `run_cmd`,
    `initialize`, `unsafe`, `@[extern]`, `implemented_by`, `native_decide`, `IO.`, `System.`, new syntax, elaborators,
    macros, notation, ...) is skipped (one hash-pinned exception, NOTATION_ALLOWLIST), and so is a file importing anything outside Mathlib.*, Collatz.*, Erdos1135.*,
    FormalConjectures.*, Challenge, Lean.Elab.Tactic.Omega (exactly), or (transitively) a skipped file. `init` counts
    only inside an attribute (`@[init ..]`, `attribute [init] ..`: Lean has no `init` command), a mid-line `#s` /
    `#Sfin` is Finset-card notation (see card_notation), and raw strings and interpolated strings are refused;
  * only .lean sources are copied, into our own project (~/lean/collatz-local/ledger/src); no lakefile is run;
  * `lean` runs under a deny-by-default `sandbox-exec` profile (see sandbox_profile): no network, no exec of other
    programs, no fork, no mach services; reads only the toolchain, packages, sources and build dir (never secrets);
    writes only into ledger/build;
  * --jobs N runs N compiles at once (each its own sandboxed lean), refused when N x the observed peak footprint
    exceeds free RAM, or N x the observed peak resident size exceeds --mem-gb (as ./p jobs counts); each is logged to ~/lean/usage.log (secs, peak MB, footprint MB).
Incremental: a module is rebuilt when its source text changed (sha256 next to the olean) or an olean it imports
(transitively) is newer; each build merges into deps-exact.json, replacing only the nodes of the modules it extracted.
Finished modules' records are also written there while the build runs (every few modules, and on SIGTERM), so a
stopped build keeps them; the next build extracts their declarations.
The extractor is our own Lean file (`Expr.getUsedConstants` on type and value of every constant of the target
modules), run in the same sandbox.
"""

from __future__ import annotations

import argparse
import ctypes
import fnmatch
import hashlib
import json
import os
import random
import re
import signal
import subprocess
import sys
import threading
import time
from collections import Counter
from collections.abc import Callable, Iterable, Sequence
from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor
from concurrent.futures import wait as wait_any
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from principia import leanfiles, paths

LEAN_HOME = Path(os.path.expanduser("~/lean"))
PROJECT = LEAN_HOME / "collatz-local"
TOOLCHAIN = Path(os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0"))
USAGE_LOG = LEAN_HOME / "usage.log"
CACHE_NAME = "deps-exact.json"
BACKOFF = (
    60,
    180,
    600,
)  # seconds between fetch retries (platform DB overloaded at times)

# ---------------------------------------------------------------- scanner
# Words that can run code at elaboration time, or define new syntax / elaborators. Matched on code with comments and
# string/char literals blanked out, as whole tokens.
FORBIDDEN_WORDS = (
    "run_cmd",
    "run_elab",
    "run_meta",
    "run_tac",
    "by_elab",
    "simproc",  # user meta code that simp runs
    "dsimproc",
    "builtin_simproc",
    "builtin_dsimproc",
    "simproc_decl",
    "dsimproc_decl",
    "NormNumExt",  # tactic extensions: their code runs during elaboration
    "PositivityExt",
    "initialize",
    "builtin_initialize",
    "unsafe",
    "implemented_by",
    "native_decide",
    "elab",
    "elab_rules",
    "macro",
    "macro_rules",
    "syntax",
    "declare_syntax_cat",
    "notation",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "binder_predicate",
    "meta",
    "extern",
    "export",
    "command_elab",
    "term_elab",
    "tactic_elab",
    "csimp",
    "decide!",
    "ofReduceBool",
    "Lean.ofReduceBool",
    "MetaM",
    "TacticM",
    "TermElabM",
    "CommandElabM",
    "CoreM",
    "MacroM",
    "IO",
    "EIO",
    "BaseIO",
    "Lean.Elab",
    "Lean.Meta",
    "Lean.Parser",
)
FORBIDDEN_PREFIXES = (
    "IO.",
    "System.",
    "Lean.Elab.",
    "Lean.Meta.",
    "Lean.Parser.",
    "Lean.Environment",
)
ALLOWED_HASH = {
    "check",
    "print",
    "reduce",
    "synth",
    "help",
    "lint",
}  # `#` commands that only read
INIT_ATTRS = ("init", "builtin_init")  # refused only inside an attribute bracket
EXTRA_IMPORTS = ("Lean.Elab.Tactic.Omega",)  # user approved 22 Dec; exactly this name
EXTRA_IMPORT_LINE = re.compile(
    r"^[ \t]*import[ \t]+(?:%s)[ \t]*$" % "|".join(map(re.escape, EXTRA_IMPORTS)),
    re.M,
)  # blanked for the token pass only: its name contains the forbidden prefix Lean.Elab.
# One-file exception, approved by the user 22 Dec 2026: one ledger file, its `notation` refusal only (line 18, a plain
# `local notation "Meets" => ...` abbreviation). (module, sha256 of the text that gets staged and compiled): any change
# to the file voids it, and every other reason still refuses. Do not add entries without the user's approval.
NOTATION_ALLOWLIST: frozenset[tuple[str, str]] = frozenset(
    {
        (
            "Collatz.Community.Ledger.OriginalSparseFirstFailure",
            "3dfca556982d3059712a6e92480acdd2b0bc86f17c09189e18d9eda82208d8d4",
        ),
        # second file, approved by the user 22 Dec 2026 (~02:35 UTC): line 21 `local notation "Joined" => ...`
        (
            "Collatz.Community.Ledger.OriginalSparseComponentSeparation",
            "fde9872b7d3fac165ce5fdb422f66d0f33faafa40e4e0f573f0197b05a7de0ef",
        ),
    }
)
ATTR_OPEN = re.compile(r"@\s*\[|(?<![\w'.])attribute\s*\[")
BRACKET = re.compile(r"[\[\]]")
# a string starting after one of these may be interpolated: code inside its braces would be blanked with the string
INTERPOLATES = re.compile(
    r"(?:[\w'?]!|\]|(?<![\w'])(?:throwError|logInfo|logWarning|logError)(?:At\s+[\w'.]+)?|(?<![\w'])dbg_trace)\s*$"
)
RAW_STRING = re.compile(r"(?<![\w'.])r#*$")
TOKEN = re.compile(r"#?[A-Za-z_][\w'!?]*(?:\.[A-Za-z_][\w'!?]*)*!?")
IMPORT = re.compile(r"^\s*import\s+(.+?)\s*$")


_OPEN = re.compile(r"/-|--|\"|'")
_NEST = re.compile(r"/-|-/")
_STR_BODY = re.compile(r'(?:[^"\\]|\\[\s\S])*')
_CHAR = re.compile(r"'(?:\\.[^']{0,8}|[^'\\\n])'")


def _blanked(s: str) -> str:
    return re.sub(r"[^\n]", " ", s)


def blank_code(text: str, strings: list[tuple[int, int]] | None = None) -> str:
    """The text with comments (nested block, line, docstrings) and string/char literals replaced by spaces.
    Newlines are kept so positions stay meaningful. Jumps between the special characters with regexes (the snapshot
    is ~1 GB of source); tests check it against the plain character loop it replaced. `strings` collects the string literals' spans."""
    out: list[str] = []
    i, n = 0, len(text)
    while i < n:
        m = _OPEN.search(text, i)
        if m is None:
            out.append(text[i:])
            break
        j = m.start()
        out.append(text[i:j])
        tok = m.group(0)
        if tok == "/-":
            depth, k = 1, j + 2
            while depth and k < n:
                mm = _NEST.search(text, k)
                if mm is None:
                    k = n
                    break
                depth += 1 if mm.group(0) == "/-" else -1
                k = mm.end()
            out.append(_blanked(text[j:k]))
            i = k
        elif tok == "--":
            k = text.find("\n", j)
            k = n if k < 0 else k
            out.append(" " * (k - j))
            i = k
        elif tok == '"':
            sm = _STR_BODY.match(text, j + 1)  # always matches (possibly empty)
            k = sm.end() if sm else j + 1
            if k < n and text[k] == '"':
                k += 1
            elif k < n:  # a lone backslash at the very end
                k = n
            out.append(_blanked(text[j:k]))
            if strings is not None:
                strings.append((j, k))
            i = k
        else:  # "'": a char literal 'x' or '\n' (a prime after an identifier, h', is not one)
            if j == 0 or not (text[j - 1].isalnum() or text[j - 1] in "_'!?."):
                cm = _CHAR.match(text, j)
                if cm:
                    out.append(" " * len(cm.group(0)))
                    i = cm.end()
                    continue
            out.append("'")
            i = j + 1
    return "".join(out)


def imports_of(text: str) -> list[str]:
    mods: list[str] = []
    for ln in blank_code(text).split("\n"):
        m = IMPORT.match(ln)
        if m:
            mods += m.group(1).split()
    return mods


LEDGER_PREFIXES = (
    "Collatz.",
    "Erdos1135.",
    "FormalConjectures.",  # the snapshot's one-file port (Erdos1135.Basic imports it)
)  # server namespaces whose files we scan and compile


def is_ledger(mod: str) -> bool:
    return mod == "Challenge" or mod.startswith(LEDGER_PREFIXES)


def import_allowed(mod: str) -> bool:
    return (
        is_ledger(mod)
        or mod == "Mathlib"
        or mod.startswith("Mathlib.")
        or mod in EXTRA_IMPORTS
    )


def odd_import(code: str) -> bool:
    """An `import` that imports_of does not see (name on the next line, `public import`, ...): refuse the file."""
    plain = sum(1 for ln in code.split("\n") if IMPORT.match(ln))
    return plain != len(re.findall(r"(?<![\w.'])import(?![\w'])", code))


def attribute_spans(code: str) -> list[tuple[int, int]]:
    """Spans of `@[...]` and `attribute [...]` in blanked code (an unclosed bracket runs to the end)."""
    spans: list[tuple[int, int]] = []
    for m in ATTR_OPEN.finditer(code):
        depth, end = 1, len(code)
        for b in BRACKET.finditer(code, m.end()):
            depth += 1 if b.group(0) == "[" else -1
            if not depth:
                end = b.end()
                break
        spans.append((m.start(), end))
    return spans


def card_notation(name: str) -> bool:
    """Is a mid-line `#name` a Finset card (`#s`, `#A`, `#Sfin`, `#p.support`, `#univ`) rather than a command? Commands
    are lower-case words of 3+ letters (Lean accepts them mid-line, so those are still refused there)."""
    head = name.split(".")[0]
    return len(head.rstrip("'!?")) <= 2 or head[0].isupper() or head == "univ"


def scan(text: str) -> list[str]:
    """Reasons to refuse compiling this file (empty list: OK). Conservative: a false skip is fine, a miss is not."""
    reasons: list[str] = []
    strings: list[tuple[int, int]] = []
    code = blank_code(text, strings)
    for mod in imports_of(text):
        if not import_allowed(mod):
            reasons.append(f"import {mod}")
    if odd_import(code):
        reasons.append("unusual import form")
    if "«" in code or "»" in code:
        reasons.append(
            "guillemet identifier"
        )  # «...» can spell any name past the token check
    for a, b in strings:
        before = code[max(0, a - 200) : a]
        if RAW_STRING.search(before):
            reasons.append("raw string")  # blank_code would mis-read where it ends
            break
        if "{" in text[a:b] and INTERPOLATES.search(before):
            reasons.append("interpolated string")
            break
    attrs = attribute_spans(code)
    seen: set[str] = set()
    for m in TOKEN.finditer(EXTRA_IMPORT_LINE.sub(lambda x: _blanked(x[0]), code)):
        tok = m.group(0)
        if tok.startswith("#"):
            name = tok[1:]
            line = code[code.rfind("\n", 0, m.start()) + 1 : m.start()]
            if line.strip() and card_notation(name):
                continue
            if name not in ALLOWED_HASH and tok not in seen:
                seen.add(tok)
                reasons.append(tok)
            continue
        hit = tok if tok in FORBIDDEN_WORDS else None
        if tok in INIT_ATTRS and any(a <= m.start() < b for a, b in attrs):
            hit = tok
        if hit is None:
            hit = next((p for p in FORBIDDEN_PREFIXES if tok.startswith(p)), None)
        if hit is None:
            # dotted access to a forbidden root, e.g. `Foo.unsafe` is fine, but `IO` as any segment start is not
            first = tok.split(".")[0]
            hit = first if first in ("IO", "System", "EIO", "BaseIO") else None
        if hit and hit not in seen:
            seen.add(hit)
            reasons.append(hit)
    return reasons


def scan_module(mod: str, text: str) -> tuple[list[str], bool]:
    """scan(), then NOTATION_ALLOWLIST. -> (reasons, whether the allowlist dropped a reason)."""
    reasons = scan(text)
    if "notation" in reasons and (mod, source_hash(text)) in NOTATION_ALLOWLIST:
        return [r for r in reasons if r != "notation"], True
    return reasons, False


# ---------------------------------------------------------------- proof stubs (--stub)
class StubError(ValueError):
    """A shape the stubber does not recognise, at `line`."""

    def __init__(self, line: int) -> None:
        super().__init__(f"stub: unrecognised shape at line {line}")


_PROOF_DECL = re.compile(r"(?<![\w'.`])(theorem|lemma|example)(?![\w'])")
_MODIFIERS = re.compile(
    r"(?:\s|@\[[^\]\n]*\]|private\b|protected\b|noncomputable\b|nonrec\b|scoped\b|local\b)*"
)
# words that begin a top-level command: where a proof ends
_COMMAND = re.compile(
    r"(?:(?:theorem|lemma|def|abbrev|instance|structure|inductive|class|example|namespace|section|end|open|variable|"
    r"universe|set_option|attribute|private|protected|noncomputable|nonrec|scoped|local|omit|include|export|"
    r"axiom|opaque|deriving|alias|mutual)(?![\w'.])|@\[|#[a-z])"
)
_CONTINUES = re.compile(r"\||(?:where|termination_by|decreasing_by|by)(?![\w'])")
# none of these can be inside a proof we are about to delete
_INSIDE = re.compile(
    r"(?<![\w'.`])(?:theorem|lemma|def|abbrev|structure|inductive|instance|namespace|mutual)(?![\w'])|"
    r"(?m:^[ \t]*(?:end(?![\w'])|@\[))"
)
_SIG_TOKEN = re.compile(
    r"[(\[{⟨⦃]|[)\]}⟩⦄]|:=|(?<![\w'.])(?:let|have|letI|haveI|match|where)(?![\w'])|"
    r"(?m:^[ \t]*\|(?!\|)(?=[^|\n]*=>))"
)


def _proof_start(code: str, at: int, stop: int) -> int | None:
    """Where the proof of the declaration whose signature starts at `at` begins: its `:=`, `where`, or first
    equation `|`. None: not recognised."""
    depth = lets = 0
    matched = False
    for m in _SIG_TOKEN.finditer(code, at, stop):
        tok = m.group(0).strip()
        if tok in "([{⟨⦃":
            depth += 1
        elif tok in ")]}⟩⦄":
            depth -= 1
        elif depth:
            continue
        elif tok in ("let", "have", "letI", "haveI"):
            lets += 1
        elif tok == "match":
            matched = True
        elif tok == ":=":
            if not lets:
                return m.start()
            lets -= 1
        elif tok == "where":
            return m.start()
        else:  # a line-leading `| pattern =>`: an equation proof, unless the statement has a `match`
            return None if matched else m.end() - 1
    return None


def stub_text(text: str) -> tuple[str, int]:
    """Replace the proof of every theorem, lemma and example with `:= sorry`; all other bytes are kept. -> (new text,
    proofs replaced). Raises StubError rather than guess."""
    strings: list[tuple[int, int]] = []
    code = blank_code(text, strings)
    for a, b in strings:  # a string is code: a proof may end with one
        code = code[:a] + '"' * (b - a) + code[b:]

    def line_of(pos: int) -> int:
        return code.count("\n", 0, pos) + 1

    mutual = re.search(r"(?<![\w'.])mutual(?![\w'])", code)
    if mutual:
        raise StubError(line_of(mutual.start()))
    cuts: list[tuple[int, int]] = []
    done = 0  # end of the last replaced proof
    for m in _PROOF_DECL.finditer(code):
        bol = code.rfind("\n", 0, m.start()) + 1
        prefix = code[bol : m.start()]
        if m.start() < done or not (
            _MODIFIERS.fullmatch(prefix) or prefix.rstrip().endswith(" in")
        ):
            raise StubError(line_of(m.start()))
        stop = len(code)  # the next top-level command
        for ln in re.compile(r"(?m)^(?=\S)").finditer(code, m.end()):
            if _CONTINUES.match(code, ln.start()):
                continue
            if _COMMAND.match(code, ln.start()):
                stop = ln.start()
                break
            if _proof_start(code, m.end(), ln.start()) is not None:  # inside the proof
                raise StubError(line_of(ln.start()))
        start = _proof_start(code, m.end(), stop)
        if start is None:
            raise StubError(line_of(m.start()))
        end = start + len(code[start:stop].rstrip())
        inside = _INSIDE.search(code, start, end)
        if inside:
            raise StubError(line_of(inside.start()))
        cuts.append((start, end))
        done = end
    for start, end in reversed(cuts):
        text = text[:start] + ":= sorry" + text[end:]
    return text, len(cuts)


# ---------------------------------------------------------------- import closure
def module_path(mod: str) -> str:
    return mod.replace(".", "/") + ".lean"


def _fetch_gently(f: dict[str, Any]) -> Path:
    last: BaseException | None = None
    for wait in (0, *BACKOFF):
        if wait:
            print(
                f"lean exact: fetch failed ({last}); retrying in {wait}s",
                file=sys.stderr,
            )
            time.sleep(wait)
        try:
            return leanfiles.fetch(f)
        except (OSError, SystemExit) as e:
            last = e
    raise SystemExit(f"lean exact: could not fetch {f['path']}: {last}")


def _find(mod: str, by_path: dict[str, dict[str, Any]]) -> dict[str, Any] | None:
    p = module_path(mod)
    if p in by_path:
        return by_path[p]
    stem = p.rsplit("/", 1)[-1]
    for root in leanfiles.LEDGER_ROOTS:
        c = f"{root}/{stem}"
        if c in by_path and module_path(mod).startswith("Collatz/"):
            return by_path[c]
    return None


Reader = Callable[
    [str], "tuple[str | None, str]"
]  # module -> (text, "") or (None, why not)


def index_reader(files: list[dict[str, Any]], fetch: bool = True) -> Reader:
    """Module texts from the leanfiles index (cached copies, fetched when missing and `fetch`)."""
    by_path = {f["path"]: f for f in files}

    def read(mod: str) -> tuple[str | None, str]:
        f = _find(mod, by_path)
        if f is None:
            return None, "not in the ledger index"
        lp = leanfiles.local_path(f)
        if not lp.exists():
            if not fetch:
                return None, "not cached"
            lp = _fetch_gently(f)
            time.sleep(leanfiles.PACE)
        return lp.read_text(errors="replace"), ""

    return read


def closure(
    targets: list[str],
    files: list[dict[str, Any]],
    fetch: bool = True,
    read: Reader | None = None,
) -> dict[str, Any]:
    """Walk imports from the target modules. -> {order: [mod...] (dependencies first), skipped: {mod: [reasons]},
    texts: {mod: text}, deps: {mod: [ledger imports]}, external: [Mathlib-side imports], allowlisted: [modules in order
    that passed only thanks to NOTATION_ALLOWLIST]}. A module is skipped for its own scan, an unknown import, or a skipped import. Texts come from `read` (default: the leanfiles index)."""
    read = read or index_reader(files, fetch)
    texts: dict[str, str] = {}
    own: dict[str, list[str]] = {}
    deps: dict[str, list[str]] = {}
    external: set[str] = set()
    allowed: set[str] = set()
    stack = list(targets)
    while stack:
        mod = stack.pop()
        if mod in own:
            continue
        text, why = read(mod)
        if text is None:
            own[mod] = [why]
            deps[mod] = []
            continue
        texts[mod] = text
        own[mod], used = scan_module(mod, text)
        if used:
            allowed.add(mod)
        ims = imports_of(text)
        deps[mod] = [m for m in ims if is_ledger(m)]
        external |= {m for m in ims if m == "Mathlib" or m.startswith("Mathlib.")}
        stack += [m for m in deps[mod] if m not in own]
    order: list[str] = []
    skipped: dict[str, list[str]] = {}
    state: dict[str, int] = {}

    def visit(root: str) -> None:
        """Depth-first, dependencies first; iterative (the snapshot has deep import chains)."""
        if root in state:
            return
        state[root] = 1
        bad: dict[str, list[str]] = {root: []}
        stack = [(root, iter(deps[root]))]
        while stack:
            m, it = stack[-1]
            d = next(it, None)
            if d is not None:
                st = state.get(d)
                if st == 2:
                    if d in skipped:
                        bad[m].append(d)
                elif st == 1:
                    skipped[d] = ["import cycle"]
                    bad[m].append(d)
                else:
                    state[d] = 1
                    bad[d] = []
                    stack.append((d, iter(deps[d])))
                continue
            stack.pop()
            state[m] = 2
            if own[m] or bad[m]:
                skipped[m] = own[m] + [f"imports skipped {x}" for x in bad[m]]
            else:
                order.append(m)
            if stack and m in skipped:
                bad[stack[-1][0]].append(m)

    for t in targets:
        visit(t)
    return {
        "order": order,
        "skipped": skipped,
        "texts": texts,
        "deps": deps,
        "external": sorted(external),
        "allowlisted": sorted(allowed.intersection(order)),
    }


ALLOWLIST_NOTE = "passed under the allowlist (user approval, notation only)"


def allowlist_lines(cl: dict[str, Any]) -> list[str]:
    return [f"{m}: {ALLOWLIST_NOTE}" for m in cl["allowlisted"] if m in cl["order"]]


# ---------------------------------------------------------------- sandbox
def ledger_dirs(project: Path = PROJECT) -> tuple[Path, Path]:
    return project / "ledger" / "src", project / "ledger" / "build"


def _sb_str(p: Path | str) -> str:
    return '"' + str(p).replace("\\", "\\\\").replace('"', '\\"') + '"'


def secret_paths() -> list[str]:
    """Paths never readable inside the sandbox, even if a read root covers them."""
    home = Path(os.path.expanduser("~"))
    out = [
        home / n
        for n in (".ssh", ".config", ".aws", ".gnupg", "Library/Keychains", ".netrc")
    ]
    for root in (paths.ROOT, paths.data_root()):
        out += [root / "log", root / "principia.toml", root / "secrets"]
    return sorted({os.path.realpath(p) for p in out})


def sandbox_profile(
    write_dir: Path, exe: str | Path | None = None, read_dirs: Sequence[str | Path] = ()
) -> str:
    """Deny by default (so: no network, no mach-lookup, no fork, no signals or Apple events). Allowed: exec of `exe`
    only (default: lean); reads of system libraries, the toolchain, `exe`, write_dir and read_dirs, minus
    secret_paths() and *.env; writes only under write_dir and /dev/null. Lean 4.36 needs nothing else but sysctl-read.
    All paths are realpaths (/tmp is /private/tmp on macOS)."""
    w = os.path.realpath(write_dir)
    x = os.path.realpath(exe or lean_bin())
    roots = ["/System", "/usr/lib", str(TOOLCHAIN), w, *map(str, read_dirs)]
    reads = " ".join(
        f"(subpath {_sb_str(r)})"
        for r in dict.fromkeys(os.path.realpath(r) for r in roots)
    )
    maps = " ".join(
        f"(subpath {_sb_str(os.path.realpath(r))})"
        for r in ("/System", "/usr/lib", TOOLCHAIN)
    )
    devs = " ".join(f'(literal "/dev/{n}")' for n in ("null", "random", "urandom"))
    return "\n".join(
        [
            "(version 1)",
            "(deny default)",
            f"(allow process-exec (literal {_sb_str(x)}))",
            "(allow sysctl-read)",
            "(allow file-read-metadata)",  # stat only: path resolution
            f'(allow file-read* (literal "/") (literal {_sb_str(x)}) {devs} {reads})',
            f"(allow file-map-executable (literal {_sb_str(x)}) {maps})",
            f"(allow file-write* (subpath {_sb_str(w)}))",
            '(allow file-write-data (literal "/dev/null"))',
            "(deny network*)",
            "(deny mach-lookup)",
            # /System/Volumes/Data is a second name for the whole user volume
            '(deny file-read* (subpath "/System/Volumes/Data"))',
            *(f"(deny file-read* (subpath {_sb_str(p)}))" for p in secret_paths()),
            '(deny file-read* (regex #"\\.env$"))',
        ]
    )


SANDBOX_EXEC = "/usr/bin/sandbox-exec"


class SandboxUnavailable(RuntimeError):
    pass


def sandbox_exec_available() -> bool:
    """sandbox-exec exists only on macOS."""
    return sys.platform == "darwin" and os.path.exists(SANDBOX_EXEC)


def require_sandbox(what: str) -> None:
    """Refuse up front where the sandbox cannot run (Linux): `lean exact` compiles other people's Lean, which is
    never run unsandboxed, so there is deliberately no --no-sandbox-exec here."""
    if not sandbox_exec_available():
        raise SystemExit(
            f"lean exact {what}: needs macOS {SANDBOX_EXEC} (not available on {sys.platform}). It compiles other "
            "people's Lean, which we never run unsandboxed; check on the build server instead (collatz_lean_check)."
        )


def sandboxed(
    cmd: list[str], write_dir: Path, read_dirs: Sequence[str | Path] = ()
) -> list[str]:
    """`cmd` under the profile; cmd[0] is the only program it may exec."""
    if not sandbox_exec_available():  # backstop behind require_sandbox: never fall through to an unsandboxed run
        raise SandboxUnavailable(f"{SANDBOX_EXEC} not available on {sys.platform}")
    profile = sandbox_profile(write_dir, cmd[0], read_dirs)
    return [SANDBOX_EXEC, "-p", profile, *cmd]


def lean_bin() -> Path:
    return TOOLCHAIN / "bin" / "lean"


def lean_path(build: Path, project: Path = PROJECT) -> str:
    """LEAN_PATH without running lake: our build dir, each package's build lib, the toolchain lib."""
    parts = [str(build)]
    pk = project / ".lake" / "packages"
    if pk.is_dir():
        parts += sorted(
            str(d / ".lake" / "build" / "lib" / "lean")
            for d in pk.iterdir()
            if d.is_dir()
        )
    parts.append(str(TOOLCHAIN / "lib" / "lean"))
    return ":".join(parts)


TIMEOUT_RC = 124
DEFAULT_TIMEOUT = 900  # seconds per module


MEMCAP_RC = 125
DEFAULT_MAX_FOOTPRINT_GB = 12.0
POLL_SECS = 2.0
# `lean --memory` counts resident size (getrusage ru_maxrss, then task_info resident_size), which includes the shared,
# mmapped Mathlib oleans (~5 GB) that the footprint cap leaves out: it gets this much more than the cap
SHARED_ALLOWANCE_MB = 6144
# lean's abort texts, read from the v4.36.0 binary (never seen from a real run here), and allocator failures
LEAN_OOM = re.compile(r"excessive memory consumption|out of memory|bad_alloc", re.I)
FootprintReader = Callable[[int], "int | None"]  # pid -> private bytes, None: unknown
LIVE: set[subprocess.Popen[str]] = set()  # our running `time` wrappers


def read_footprint(pid: int) -> int | None:
    """Private memory of one process in bytes: phys_footprint (proc_pid_rusage, RUSAGE_INFO_V4) on macOS, else the
    resident size (/proc, then ps)."""
    if sys.platform == "darwin":
        try:
            lib = ctypes.CDLL("/usr/lib/libproc.dylib")
            buf = (ctypes.c_uint64 * 64)()  # larger than rusage_info_v4
            if lib.proc_pid_rusage(ctypes.c_int(pid), 4, ctypes.byref(buf)) == 0:
                return int(buf[9])  # 16-byte uuid, then the 8th uint64 field
        except (OSError, AttributeError):
            pass
    try:
        m = re.search(r"VmRSS:\s+(\d+) kB", Path(f"/proc/{pid}/status").read_text())
        if m:
            return int(m.group(1)) * 1024
    except OSError:
        pass
    try:
        out = subprocess.run(
            ["ps", "-o", "rss=", "-p", str(pid)],
            capture_output=True,
            text=True,
            timeout=10,
        ).stdout.strip()
        return int(out) * 1024 if out else None
    except (OSError, ValueError, subprocess.SubprocessError):
        return None


def child_pids(pid: int) -> list[int]:
    out = subprocess.run(
        ["pgrep", "-P", str(pid)], capture_output=True, text=True
    ).stdout
    return [int(k) for k in out.split()]


def kill_children(p: subprocess.Popen[str]) -> None:
    """SIGKILL our `time` wrapper's direct children by pid (p itself only if it has none)."""
    kids = child_pids(p.pid)
    for k in kids:
        try:
            os.kill(k, signal.SIGKILL)
        except ProcessLookupError:
            pass
    if not kids:
        p.kill()


class FootprintCap:
    """Is a child of `pid` over `cap_mb` (MiB) of private memory? `hit` keeps the reading that crossed it."""

    def __init__(
        self, pid: int, cap_mb: int, read: FootprintReader | None = None
    ) -> None:
        self.pid, self.cap_mb, self.read = pid, cap_mb, read or read_footprint
        self.hit = 0

    def __call__(self) -> bool:
        for k in child_pids(self.pid):
            used = self.read(k)
            if used is not None and used > self.cap_mb * 1048576:
                self.hit = used
                return True
        return False

    def reason(self) -> str:
        return f"memory cap {self.cap_mb / 1024:g} GB (footprint {self.hit / 1024**3:.1f} GB)"


def communicate_or_kill(
    p: subprocess.Popen[str],
    timeout: float,
    over: Callable[[], bool] | None = None,
    poll: float = POLL_SECS,
) -> tuple[str, str, bool]:
    """p is our `/usr/bin/time` wrapper. -> (stdout, stderr, killed). On timeout, or when `over()` (asked every `poll`
    seconds) says so, its direct children (our lean, found by parent pid) are killed by pid, so `time` still reports
    their memory; p itself only if that fails."""
    deadline = time.monotonic() + timeout
    try:
        while True:
            left = max(0.0, deadline - time.monotonic())
            try:
                out, err = p.communicate(timeout=min(left, poll) if over else left)
                return out, err, False
            except subprocess.TimeoutExpired:
                if (over is not None and over()) or time.monotonic() >= deadline:
                    break
        kill_children(p)
        try:
            out, err = p.communicate(timeout=30)
        except subprocess.TimeoutExpired:
            p.kill()
            out, err = p.communicate()
        return out, err, True
    except BaseException:
        p.kill()
        raise


def run_lean(
    args: list[str],
    build: Path,
    label: str,
    timeout: int = 3600,
    sandbox: bool = True,
    read_dirs: Sequence[str | Path] = (),
) -> tuple[int, str, int, int]:
    """Run `lean args` sandboxed (writes only under build), logged to ~/lean/usage.log. -> (rc, output, secs, peak_mb)."""
    rc, out, secs, peak, _ = run_lean_full(
        args, build, label, timeout, sandbox, read_dirs
    )
    return rc, out, secs, peak


def lean_command(
    args: list[str],
    build: Path,
    work: Path,
    read_dirs: Sequence[str | Path] = (),
    sandbox: bool = True,
) -> tuple[list[str], dict[str, str]]:
    """`lean args` and its environment: imports resolve to `build`, and `work` is the only writable dir (`build`
    itself for a compile; a fresh temp dir leaves `build` read-only)."""
    env = {
        "PATH": "/usr/bin:/bin",
        "HOME": str(work),
        "LEAN_PATH": lean_path(build),
        "TMPDIR": str(work),
    }
    cmd = [str(lean_bin()), *args]
    if sandbox:
        roots = [*read_dirs, *env["LEAN_PATH"].split(":")]
        cmd = sandboxed(cmd, work, roots)
    return cmd, env


def run_lean_full(
    args: list[str],
    build: Path,
    label: str,
    timeout: int = 3600,
    sandbox: bool = True,
    read_dirs: Sequence[str | Path] = (),
    cap_mb: int = 0,
    work: Path | None = None,
) -> tuple[int, str, int, int, int]:
    """run_lean plus the peak memory footprint in MB (private memory: the shared, mmapped Mathlib oleans that make up
    most of the ~6 GB resident size are not in it; -1 if unknown). `cap_mb` (0: none): kill lean when its footprint
    passes it, and report lean's own --memory abort the same way; rc is then MEMCAP_RC and the output is the reason.
    `work` (default: `build`) is the cwd and only writable dir."""
    if work is None:
        build.mkdir(parents=True, exist_ok=True)
    cmd, env = lean_command(args, build, work or build, read_dirs, sandbox)
    if not sandbox:  # only for the self-test's control run of our own probe
        label += " (no sandbox, control)"
    cmd = ["/usr/bin/time", "-l", *cmd]  # outside the sandbox: it has to exec
    t0 = time.time()
    p = subprocess.Popen(
        cmd,
        env=env,
        cwd=work,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
    )
    cap = FootprintCap(p.pid, cap_mb) if cap_mb else None
    LIVE.add(p)
    try:
        out, err, killed = communicate_or_kill(p, timeout, cap)
    finally:
        LIVE.discard(p)
    # lean's own --memory abort, or our poll's kill
    oom = (
        bool(cap_mb) and not killed and p.returncode != 0 and LEAN_OOM.search(out + err)
    )
    capped = bool(oom) or (cap is not None and cap.hit > 0)
    timed_out = killed and not capped
    rc = MEMCAP_RC if capped else TIMEOUT_RC if timed_out else p.returncode
    secs = int(time.time() - t0)
    m = re.search(r"(\d+)\s+maximum resident set size", err)
    peak = int(m.group(1)) // 1048576 if m else -1
    m = re.search(r"(\d+)\s+peak memory footprint", err)
    foot = int(m.group(1)) // 1048576 if m else -1
    err = "\n".join(
        ln
        for ln in err.split("\n")
        if not re.match(r"\s*\d+\s+[a-z]", ln) and "real" not in ln
    )
    now = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%MZ")
    try:
        with USAGE_LOG.open("a") as fh:
            fh.write(
                f"{now} run {label} rc={rc} secs={secs} peak_mb={peak} footprint_mb={foot} sandbox={int(sandbox)}{' timeout=1' if timed_out else ''}{' memcap=1' if capped else ''}\n"
            )
    except OSError:
        pass
    if cap is not None and capped:
        if oom:
            seen = f"footprint {foot / 1024:.1f} GB; " if foot >= 0 else ""
            why = f"memory cap {cap_mb / 1024:g} GB ({seen}lean --memory abort)"
        else:
            why = cap.reason()
        return rc, why, secs, peak, foot
    return rc, out + err, secs, peak, foot


# ---------------------------------------------------------------- compile + extract
def stage(order: list[str], texts: dict[str, str], src: Path) -> None:
    """Copy the .lean sources (text only) into our project under their module paths."""
    for m in order:
        p = src / module_path(m)
        p.parent.mkdir(parents=True, exist_ok=True)
        if not p.exists() or p.read_text() != texts[m]:
            p.write_text(texts[m])


def source_hash(text: str | bytes) -> str:
    b = text.encode() if isinstance(text, str) else text
    return hashlib.sha256(b).hexdigest()


def _out(build: Path, mod: str, ext: str) -> Path:
    return build / module_path(mod).replace(".lean", ext)


def transitive(deps: dict[str, list[str]], mod: str) -> set[str]:
    """All ledger modules `mod` imports, directly or not."""
    seen: set[str] = set()
    stack = list(deps.get(mod, []))
    while stack:
        d = stack.pop()
        if d not in seen:
            seen.add(d)
            stack += deps.get(d, [])
    return seen


def stale(mod: str, src: Path, build: Path, imports: Iterable[str] = ()) -> str | None:
    """Why `mod` needs compiling (None: its olean is current). Stale when there is no olean, when the source text
    differs from the one last compiled (sha256 in <mod>.srchash next to the olean), or when the olean of any of its
    (transitive) ledger `imports` is newer than its own. An olean from before hashes were recorded counts as current
    when it is newer than the source; its hash is recorded then."""
    olean = _out(build, mod, ".olean")
    if not olean.exists():
        return "no olean"
    h = source_hash((src / module_path(mod)).read_bytes())
    hf = _out(build, mod, ".srchash")
    if hf.exists():
        if hf.read_text().strip() != h:
            return "source changed"
    elif olean.stat().st_mtime_ns > (src / module_path(mod)).stat().st_mtime_ns:
        hf.write_text(h + "\n")
    else:
        return "source changed"
    t = olean.stat().st_mtime_ns
    for d in sorted(imports):
        od = _out(build, d, ".olean")
        if od.exists() and od.stat().st_mtime_ns > t:
            return f"import {d} rebuilt"
    return None


def compile_module(
    mod: str, src: Path, build: Path, imports: Iterable[str] = ()
) -> tuple[int, str, int, int]:
    rc, out, secs, peak, _ = compile_module_full(mod, src, build, imports)
    return rc, out, secs, peak


def compile_module_full(
    mod: str,
    src: Path,
    build: Path,
    imports: Iterable[str] = (),
    timeout: int = DEFAULT_TIMEOUT,
    cap_mb: int = 0,
) -> tuple[int, str, int, int, int]:
    """Compile one module unless current (see stale). -> (rc, output, secs, peak RSS MB, peak footprint MB)."""
    rel = module_path(mod)
    olean, ilean, hf = (_out(build, mod, e) for e in (".olean", ".ilean", ".srchash"))
    olean.parent.mkdir(parents=True, exist_ok=True)
    if stale(mod, src, build, imports) is None:
        return 0, "up to date", 0, 0, 0
    olean.unlink(missing_ok=True)  # a failed compile must not leave an old olean
    # a marker until lean succeeds: a build killed here may leave a partial olean, which must not look current
    hf.write_text("compiling\n")
    srcf = src / rel
    text = srcf.read_bytes()
    # src is readable under the sandbox, outputs go to build
    limit = [f"--memory={cap_mb + SHARED_ALLOWANCE_MB}"] if cap_mb else []
    rc, out, secs, peak, foot = run_lean_full(
        [*limit, f"--root={src}", "-o", str(olean), "-i", str(ilean), str(srcf)],
        build,
        Path(rel).name,
        timeout=timeout,
        read_dirs=[src],
        cap_mb=cap_mb,
    )
    if rc == 0:
        hf.write_text(source_hash(text) + "\n")
    else:  # a killed or failed lean may leave a partial olean
        olean.unlink(missing_ok=True)
        ilean.unlink(missing_ok=True)
        hf.unlink(missing_ok=True)
    return rc, out, secs, peak, foot


DEP_TIMEOUT = "dep timeout"
CompileFn = Callable[[str], "tuple[int, str, int, int, int]"]


def compile_all(
    order: list[str],
    deps: dict[str, list[str]],
    fn: CompileFn,
    jobs: int = 1,
    log: Callable[[str], None] | None = None,
    on_done: Callable[[str, dict[str, Any] | None, str], None] | None = None,
) -> tuple[list[str], dict[str, str], dict[str, dict[str, Any]]]:
    """Compile `order` (dependencies first) with up to `jobs` modules at once; a module starts only when all its
    ledger imports compiled. -> (compiled in completion order, failed {mod: why}, records {mod: {secs, ...}}).
    `on_done(mod, record, "")` or `on_done(mod, None, why)` is called as each compile finishes."""
    log = log or (lambda s: print(s, flush=True))
    inset = set(order)
    pending = list(order)
    done: set[str] = set()
    compiled: list[str] = []
    failed: dict[str, str] = {}
    records: dict[str, dict[str, Any]] = {}
    timed: set[str] = set()  # timed out, or waiting on one that did
    with ThreadPoolExecutor(max_workers=max(1, jobs)) as ex:
        running: dict[Future[tuple[int, str, int, int, int]], str] = {}
        while pending or running:
            for m in list(pending):
                if len(running) >= max(1, jobs):
                    break
                ds = [d for d in deps.get(m, []) if d in inset]
                if any(d in timed for d in ds):
                    failed[m] = DEP_TIMEOUT
                    timed.add(m)
                    pending.remove(m)
                elif any(d in failed for d in ds):
                    failed[m] = "a dependency failed"
                    pending.remove(m)
                elif all(d in done for d in ds):
                    running[ex.submit(fn, m)] = m
                    pending.remove(m)
            if not running:
                for m in pending:
                    failed[m] = "unschedulable (dependency outside the build order)"
                break
            fin, _ = wait_any(running, return_when=FIRST_COMPLETED)
            for f in fin:
                m = running.pop(f)
                try:
                    rc, out, secs, peak, foot = f.result()
                except Exception as e:  # noqa: BLE001 - one module's crash must not stop the others
                    rc, out, secs, peak, foot = 1, f"{type(e).__name__}: {e}", 0, 0, 0
                if rc == TIMEOUT_RC:
                    log(f"lean exact: {m} timeout {secs}s footprint {foot} MB")
                    failed[m] = f"timeout after {secs}s"
                    timed.add(m)
                    if on_done:
                        on_done(m, None, failed[m])
                    continue
                log(
                    f"lean exact: {m} rc={rc} {secs}s peak {peak} MB footprint {foot} MB"
                )
                if rc:
                    failed[m] = out.strip()[-600:]
                    if on_done:
                        on_done(m, None, failed[m])
                else:
                    done.add(m)
                    compiled.append(m)
                    records[m] = {
                        "secs": secs,
                        "peak_mb": peak,
                        "footprint_mb": foot,
                        "rebuilt": out != "up to date",
                    }
                    if on_done:
                        on_done(m, records[m], "")
    return compiled, failed, records


# ---------------------------------------------------------------- memory budget for --jobs
def available_mb() -> int:
    """RAM the system can hand out now: free + inactive + speculative + purgeable pages (macOS vm_stat), or
    MemAvailable (Linux). -1 if unknown."""
    try:
        txt = Path("/proc/meminfo").read_text()
        m = re.search(r"MemAvailable:\s+(\d+) kB", txt)
        if m:
            return int(m.group(1)) // 1024
    except OSError:
        pass
    try:
        out = subprocess.run(
            ["/usr/bin/vm_stat"], capture_output=True, text=True, timeout=10
        ).stdout
    except (OSError, subprocess.SubprocessError):
        return -1
    return parse_vm_stat(out)


def parse_vm_stat(out: str) -> int:
    m = re.search(r"page size of (\d+) bytes", out)
    if not m:
        return -1
    page = int(m.group(1))
    pages = 0
    for key in ("free", "inactive", "speculative", "purgeable"):
        k = re.search(rf"Pages {key}:\s+(\d+)", out)
        pages += int(k.group(1)) if k else 0
    return pages * page // 1048576


def observed_peak_mb(log: Path | None = None) -> int:
    """The largest per-process memory our sandboxed compiles have needed: peak footprint where usage.log records it
    (resident size counts the shared Mathlib oleans once per process, ~6 GB, and overstates N parallel runs), else the
    largest resident size, else 6000."""
    try:
        lines = [
            ln
            for ln in (log or USAGE_LOG).read_text().splitlines()
            if "sandbox=1" in ln
        ]
    except OSError:
        lines = []
    foot = [
        int(m.group(1)) for ln in lines if (m := re.search(r"footprint_mb=(\d+)", ln))
    ]
    if foot:
        return max(foot)
    rss = [int(m.group(1)) for ln in lines if (m := re.search(r"peak_mb=(\d+)", ln))]
    return max(rss) if rss else 6000


def observed_rss_mb(log: Path | None = None) -> int:
    """The largest resident size of our sandboxed compiles (what `./p jobs --mem-gb` sums over the process group:
    the shared Mathlib pages count once per lean). 9000 if unknown."""
    try:
        lines = [
            ln
            for ln in (log or USAGE_LOG).read_text().splitlines()
            if "sandbox=1" in ln
        ]
    except OSError:
        lines = []
    rss = [int(m.group(1)) for ln in lines if (m := re.search(r"peak_mb=(\d+)", ln))]
    return max(rss) if rss else 9000


def check_memory(
    jobs: int, peak_mb: int, avail_mb: int, mem_gb: float | None, rss_mb: int = 0
) -> str | None:
    """A refusal message when `jobs` compiles do not fit: N x peak footprint against the free RAM, and N x peak
    resident size (`rss_mb`, else peak_mb) against the --mem-gb budget, which is how `./p jobs` counts its cap (21 Dec:
    a --jobs 3 sample under `./p jobs run --mem-gb 20` was killed at 20.8 GB summed RSS after 6 minutes)."""
    need = jobs * peak_mb
    rss_need = jobs * (rss_mb or peak_mb)
    if mem_gb is not None and rss_need > mem_gb * 1000:
        return (
            f"{jobs} jobs x {rss_mb or peak_mb} MB resident = {rss_need} MB exceeds --mem-gb {mem_gb:g} "
            "(the summed RSS that ./p jobs caps)"
        )
    if avail_mb >= 0 and need > avail_mb:
        return f"{jobs} jobs x {peak_mb} MB = {need} MB exceeds the {avail_mb} MB of RAM free now"
    return None


# ---------------------------------------------------------------- snapshot source (anton's ledger snapshot clone)
DEFAULT_SNAPSHOT = LEAN_HOME / "snapshots" / "collatz-lean-ledger-snapshot"
SNAPSHOT_ROOTS = ("Collatz", "Erdos1135", "FormalConjectures")
SEGMENT = re.compile(r"[A-Za-z_][\w']*")


def snapshot_reader(snap: Path) -> Reader:
    """Module texts read from the snapshot clone (text only; nothing in it is run). Refuses any path through a
    symlink, so a planted link cannot pull a file from outside the clone into our project."""
    root = Path(os.path.realpath(snap))

    def read(mod: str) -> tuple[str | None, str]:
        p = root / module_path(mod)
        if not os.path.lexists(p):
            return None, "not in the snapshot"
        if os.path.realpath(p) != str(p):
            return None, "symlink in the snapshot"
        if not p.is_file():
            return None, "not in the snapshot"
        return p.read_text(errors="replace"), ""

    return read


def snapshot_modules(snap: Path) -> list[str]:
    """Every ledger module in the snapshot (Collatz.*, Erdos1135.*, Challenge); symlinks and names that are not plain
    identifiers are left out."""
    root = Path(os.path.realpath(snap))
    mods: list[str] = []
    if (root / "Challenge.lean").is_file() and not (
        root / "Challenge.lean"
    ).is_symlink():
        mods.append("Challenge")
    for top in SNAPSHOT_ROOTS:
        for dirpath, dirnames, filenames in os.walk(root / top):  # followlinks=False
            dirnames[:] = sorted(
                d for d in dirnames if not os.path.islink(os.path.join(dirpath, d))
            )
            for fn in sorted(filenames):
                fp = Path(dirpath) / fn
                if not fn.endswith(".lean") or fp.is_symlink():
                    continue
                segs = fp.relative_to(root).with_suffix("").parts
                if all(SEGMENT.fullmatch(s) for s in segs):
                    mods.append(".".join(segs))
    return mods


def snapshot_commit(snap: Path) -> str | None:
    """The clone's HEAD commit, read from .git files (no git command is run in the clone)."""
    g = Path(snap) / ".git"
    try:
        head = (g / "HEAD").read_text().strip()
        if not head.startswith("ref: "):
            return head if re.fullmatch(r"[0-9a-f]{40}", head) else None
        ref = head[5:]
        rf = g / ref
        if rf.is_file():
            return rf.read_text().strip()
        for ln in (g / "packed-refs").read_text().splitlines():
            parts = ln.split()
            if len(parts) == 2 and parts[1] == ref:
                return parts[0]
    except OSError:
        return None
    return None


def snapshot_module_of(name: str, mods: list[str]) -> str:
    """A module name, a path inside the snapshot, or a unique file stem -> module name."""
    if name.endswith(".lean"):
        name = name.removesuffix(".lean").replace("/", ".")
    if name in mods:
        return name
    hits = [m for m in mods if m.rsplit(".", 1)[-1] == name or m.endswith("." + name)]
    if len(hits) != 1:
        raise SystemExit(
            f"lean exact: {name!r} matches {len(hits)} snapshot modules"
            + (": " + ", ".join(hits[:8]) if hits else "")
        )
    return hits[0]


def skip_summary(skipped: dict[str, list[str]], top: int = 15) -> list[tuple[str, int]]:
    """Top reasons modules were skipped: each module's own reasons (imports grouped by their first segment), or
    'imports a skipped file' when that is its only reason."""
    c: Counter[str] = Counter()
    for why in skipped.values():
        own = [r for r in why if not r.startswith("imports skipped ")]
        if not own:
            c["imports a skipped file (only)"] += 1
        for r in dict.fromkeys(
            "import " + r.split()[1].split(".")[0] + ".*"
            if r.startswith("import ")
            else r
            for r in own
        ):
            c[r] += 1
    return c.most_common(top)


# The clone is only as new as its last upstream push, and the ledger grows daily (#529: 3567 modules missing on
# 23 Dec). So named targets read through to the live ledger index for what the clone lacks or holds in an older version.
# Those texts are other people's code like the clone's: same scan, same sandbox, nothing run.
def live_files() -> list[dict[str, Any]]:
    """The live ledger file index, or [] when it can't be had (offline with nothing cached)."""
    try:
        return leanfiles.load_index()
    except (OSError, ValueError, SystemExit) as e:
        print(f"lean exact: no live ledger index ({e}); snapshot only", file=sys.stderr)
        return []


def live_modules(files: list[dict[str, Any]]) -> list[str]:
    """Ledger module names in the live index; paths that are not plain identifiers are left out."""
    mods: list[str] = []
    for f in files:
        p = f["path"]
        if p.endswith(".lean"):
            segs = p.removesuffix(".lean").split("/")
            if all(SEGMENT.fullmatch(s) for s in segs) and is_ledger(".".join(segs)):
                mods.append(".".join(segs))
    return mods


def overlay_reader(
    snap: Reader, files: list[dict[str, Any]], fetch: bool, used: set[str]
) -> Reader:
    """`snap`, falling back to the live ledger for modules it lacks or whose live sha differs. Modules served from
    the live ledger are added to `used`. A refusal by `snap` other than absence (a symlink) is kept."""
    live = index_reader(files, fetch)
    by_path = {f["path"]: f for f in files}

    def read(mod: str) -> tuple[str | None, str]:
        text, why = snap(mod)
        if text is None and why != "not in the snapshot":
            return text, why
        if text is not None:
            sha = by_path.get(module_path(mod), {}).get("sha")
            if not sha or sha == source_hash(text):
                return text, why
        new, new_why = live(mod)
        if new is None:
            return (text, why) if text is not None else (None, f"{why}; {new_why}")
        used.add(mod)
        return new, ""

    return read


def _snapshot_target(name: str, known: list[str], live: list[str]) -> str:
    try:
        return snapshot_module_of(name, known)
    except SystemExit:
        extra = sorted(set(live) - set(known))
        if not extra:
            raise
        return snapshot_module_of(name, known + extra)


# ---------------------------------------------------------------- extract
EXTRACT = """import Lean
import {imports}
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mods := env.header.moduleNames
  let isOurs (m : Name) : Bool := (`Collatz).isPrefixOf m || (`Erdos1135).isPrefixOf m || m == `Challenge
  for i in [0:mods.size] do
    let m := mods[i]!
    if !(isOurs m) then continue
    for n in env.header.moduleData[i]!.constNames do
      let some ci := env.find? n | continue
      let kind := match ci with
        | .thmInfo _ => "theorem" | .defnInfo _ => "def" | .axiomInfo _ => "axiom"
        | .opaqueInfo _ => "opaque" | .inductInfo _ => "inductive" | .ctorInfo _ => "ctor"
        | .recInfo _ => "rec" | .quotInfo _ => "quot"
      let used := ci.type.getUsedConstants ++ (match ci.value? (allowOpaque := true) with
        | some v => v.getUsedConstants | none => #[])
      let mut ours : Array String := #[]
      let mut other : Nat := 0
      for c in used.toList.eraseDups do
        match env.getModuleIdxFor? c with
        | some j => if isOurs mods[j.toNat]! then ours := ours.push c.toString else other := other + 1
        | none => pure ()
      IO.println ("D\\t" ++ n.toString ++ "\\t" ++ m.toString ++ "\\t" ++ kind ++ "\\t" ++
        (if ((privateToUserName? n).getD n).isInternalDetail then "1" else "0") ++ "\\t" ++ toString other ++ "\\t" ++ " ".intercalate ours.toList)
"""


def extractor_source(modules: list[str]) -> str:
    return EXTRACT.replace("{imports}", "\nimport ".join(modules))


def parse_extract(out: str) -> dict[str, dict[str, Any]]:
    raw: dict[str, dict[str, Any]] = {}
    for ln in out.split("\n"):
        if not ln.startswith("D\t"):
            continue
        parts = ln.split("\t")
        if len(parts) < 7:
            continue
        _, n, mod, kind, internal, other, ours = parts[:7]
        raw[n] = {
            "module": mod,
            "kind": kind,
            "internal": internal == "1",
            "mathlib": int(other),
            "uses": ours.split() if ours else [],
        }
    return raw


PRIVATE = re.compile(r"^_private\.[\w.']+?\.0\.")


def user_name(n: str) -> str:
    return PRIVATE.sub("", n)


def fold(raw: dict[str, dict[str, Any]]) -> dict[str, dict[str, Any]]:
    """Public view: internal constants (match_, proof_, eq_ lemmas, ...) are inlined into their users; private names
    are shown as written. -> {name: {module, kind, mathlib, uses: [names]}}."""

    def expand(n: str, seen: set[str]) -> set[str]:
        out: set[str] = set()
        for u in raw.get(n, {}).get("uses", []):
            if u in seen:
                continue
            seen.add(u)
            if raw.get(u, {}).get("internal"):
                out |= expand(u, seen)
            else:
                out.add(user_name(u))
        return out

    g: dict[str, dict[str, Any]] = {}
    for n, d in raw.items():
        if d["internal"]:
            continue
        un = user_name(n)
        uses = sorted(expand(n, {n}) - {un})
        g[un] = {
            "module": d["module"],
            "kind": d["kind"],
            "mathlib": d["mathlib"],
            "uses": uses,
        }
    return g


EXTRACT_CHUNK = 150  # modules per extractor run


def extract(
    compiled: list[str], bdir: Path, chunk: int = EXTRACT_CHUNK
) -> tuple[dict[str, dict[str, Any]], int]:
    """Run our extractor over the compiled modules (sandboxed), `chunk` modules per run. Each run dumps every ledger
    constant it sees (so aux constants of imports fold correctly) and keeps the nodes of its own modules.
    -> (folded graph, peak MB)."""
    ex = bdir / "Extract.lean"
    graph: dict[str, dict[str, Any]] = {}
    peak = 0
    for i in range(0, len(compiled), max(1, chunk)):
        part = compiled[i : i + max(1, chunk)]
        ex.write_text(extractor_source(part))
        rc, out, secs, pk = run_lean([f"--root={bdir}", str(ex)], bdir, "Extract.lean")
        peak = max(peak, pk)
        print(
            f"lean exact: extract {len(part)} modules rc={rc} {secs}s peak {pk} MB",
            flush=True,
        )
        if rc:
            raise SystemExit("lean exact: extractor failed:\n" + out[-2000:])
        want = set(part)
        graph.update(
            {n: d for n, d in fold(parse_extract(out)).items() if d["module"] in want}
        )
    return graph, peak


def cache_path() -> Path:
    return leanfiles.cache_dir() / CACHE_NAME


def load_exact() -> dict[str, Any]:
    try:
        return json.loads(cache_path().read_text())
    except (OSError, ValueError):
        raise SystemExit(
            "lean exact: no exact graph yet; run `./p lean exact build <targets>` (heavy: run it via ./p jobs run)"
        ) from None


def merge_cache(
    old: dict[str, Any], run: dict[str, Any], graph: dict[str, dict[str, Any]]
) -> dict[str, Any]:
    """Fold one build into the cache: the nodes of every module extracted in this run replace that module's old nodes
    (keyed by declaration); everything else stays. Per-module records (built_at, source_hash, snapshot, secs, ...)
    are updated for the modules this run compiled."""
    extracted = set(run["extracted"])
    nodes = {
        n: d
        for n, d in old.get("nodes", {}).items()
        if d.get("module") not in extracted
    }
    nodes.update(graph)
    ok = set(run["compiled"])
    failed = {
        m: w
        for m, w in old.get("failed", {}).items()
        if m not in ok and m not in run["skipped"]
    }
    failed.update(run["failed"])
    skipped = {
        m: w
        for m, w in old.get("skipped", {}).items()
        if m not in ok and m not in run["failed"]
    }
    skipped.update(run["skipped"])
    compiled = sorted((set(old.get("compiled", [])) | ok) - set(failed) - set(skipped))
    modules = dict(old.get("modules", {}))
    for m in failed:
        modules.pop(m, None)
    modules.update(run["modules"])
    runs = [
        *old.get("runs", []),
        {k: run[k] for k in ("built_at", "snapshot", "jobs", "wall_secs") if k in run}
        | {
            "compiled": len(ok),
            "rebuilt": len(extracted),
            "failed": len(run["failed"]),
        },
    ][-50:]
    return {
        "targets": list(dict.fromkeys([*old.get("targets", []), *run["targets"]])),
        "compiled": compiled,
        "failed": failed,
        "skipped": skipped,
        "peak_mb": max(old.get("peak_mb", 0), run["peak_mb"]),
        "lean": "v4.36.0",
        "built_at": run["built_at"],
        "snapshot": run.get("snapshot") or old.get("snapshot"),
        "modules": modules,
        "runs": runs,
        "nodes": nodes,
    }


def write_cache(data: dict[str, Any]) -> None:
    """Atomic: a temporary file, then rename."""
    p = cache_path()
    p.parent.mkdir(parents=True, exist_ok=True)
    tmp = p.with_suffix(f".{os.getpid()}.tmp")
    tmp.write_text(json.dumps(data, indent=1, sort_keys=True))
    tmp.replace(p)


def read_cache() -> dict[str, Any]:
    try:
        return json.loads(cache_path().read_text())
    except (OSError, ValueError):
        return {}


CHECKPOINT_EVERY = 25  # modules
CHECKPOINT_SECS = 30.0


class Checkpoint:
    """Writes finished modules into the cache while a build runs. A compiled module's record carries
    `pending_extract` until a build extracts its declarations."""

    def __init__(
        self,
        texts: dict[str, str],
        commit: str | None,
        every: int = CHECKPOINT_EVERY,
        secs: float = CHECKPOINT_SECS,
        marks: dict[str, dict[str, Any]] | None = None,
        live: set[str] | None = None,
    ) -> None:
        self.texts, self.commit, self.every, self.secs = texts, commit, every, secs
        self.live = live or set()  # read from the live ledger, not the snapshot
        self.marks = marks or {}
        self.pending: dict[str, tuple[dict[str, Any] | None, str]] = {}
        self.last = time.monotonic()

    def add(self, mod: str, rec: dict[str, Any] | None, why: str) -> None:
        self.pending[mod] = (rec, why)
        if len(self.pending) >= self.every or time.monotonic() - self.last >= self.secs:
            self.flush()

    def flush(self) -> None:
        self.last = time.monotonic()
        if not self.pending:
            return
        old = read_cache()
        modules = dict(old.get("modules", {}))
        failed = dict(old.get("failed", {}))
        compiled = set(old.get("compiled", []))
        now = datetime.now(timezone.utc).isoformat(timespec="seconds")
        changed = False
        for m, (rec, why) in list(self.pending.items()):
            if rec is None:
                failed[m] = why
                compiled.discard(m)
                modules.pop(m, None)
                changed = True
            elif rec["rebuilt"] or m not in modules:  # else: already recorded
                failed.pop(m, None)
                modules[m] = {
                    "built_at": now,
                    "source_hash": source_hash(self.texts[m]),
                    "snapshot_commit": None if m in self.live else self.commit,
                    "pending_extract": True,
                    **self.marks.get(m, {}),
                    **{k: rec[k] for k in ("secs", "peak_mb", "footprint_mb")},
                }
                changed = True
        if changed:
            empty: dict[str, Any] = {
                "targets": [],
                "skipped": {},
                "peak_mb": 0,
                "lean": "v4.36.0",
                "built_at": now,
                "snapshot": None,
                "runs": [],
                "nodes": {},
            }
            write_cache(
                empty
                | old
                | {
                    "modules": modules,
                    "failed": failed,
                    "compiled": sorted(compiled),
                }
            )
        self.pending.clear()


def _skip_where(cl: dict[str, Any], why: Callable[[str], str | None]) -> dict[str, Any]:
    """Move the modules of `order` that `why` gives a reason for, and their users, to `skipped`."""
    order: list[str] = []
    skipped: dict[str, list[str]] = dict(cl["skipped"])
    out: set[str] = set()
    for m in cl["order"]:  # dependencies first
        bad = [d for d in cl["deps"].get(m, []) if d in out]
        own = why(m)
        if own:
            skipped[m] = [own]
        elif bad:
            skipped[m] = [f"imports skipped {d}" for d in bad]
        else:
            order.append(m)
            continue
        out.add(m)
    return {**cl, "order": order, "skipped": skipped}


def _matches(mod: str, globs: Sequence[str]) -> bool:
    return any(fnmatch.fnmatchcase(mod, g) for g in globs)


def apply_excludes(cl: dict[str, Any], globs: Sequence[str]) -> dict[str, Any]:
    """Skip modules matching a glob (module names, case-sensitive), and their users."""
    return _skip_where(cl, lambda m: "excluded" if _matches(m, globs) else None)


def apply_stubs(cl: dict[str, Any], globs: Sequence[str]) -> dict[str, Any]:
    """For modules matching a glob, put the stubbed text in `texts`; `stubs` = {mod: proofs replaced}. A module the
    stubber does not understand is skipped (never compiled unstubbed), with its users."""
    texts = dict(cl["texts"])
    stubs: dict[str, int] = {}
    refused: dict[str, str] = {}
    for m in cl["order"]:
        if _matches(m, globs):
            try:
                texts[m], n = stub_text(texts[m])
            except StubError as e:
                refused[m] = str(e)
                continue
            if n:
                stubs[m] = n
    return {**_skip_where(cl, refused.get), "texts": texts, "stubs": stubs}


def stub_marks(
    order: Sequence[str], deps: dict[str, list[str]], stubs: dict[str, int]
) -> dict[str, dict[str, Any]]:
    """Per module of `order`: {stubbed, stubbed_proofs} and/or {depends_on_stub} (some import, however deep, is
    stubbed); clean modules get {}."""
    tainted: set[str] = set()
    marks: dict[str, dict[str, Any]] = {}
    for m in order:  # dependencies first
        mark: dict[str, Any] = {}
        if m in stubs:
            mark = {"stubbed": True, "stubbed_proofs": stubs[m]}
        if any(d in tainted for d in deps.get(m, [])):
            mark["depends_on_stub"] = True
        if mark:
            tainted.add(m)
        marks[m] = mark
    return marks


MARK_KEYS = ("stubbed", "stubbed_proofs", "depends_on_stub")


def mark_cache(res: dict[str, Any], marks: dict[str, dict[str, Any]]) -> None:
    """Set (or clear) the stub marks of this build's modules on their records and declarations."""
    for m, mark in marks.items():
        rec = res["modules"].get(m)
        if rec is not None:
            for k in MARK_KEYS:
                rec.pop(k, None)
            rec.update(mark)
    for d in res["nodes"].values():
        mark = marks.get(d["module"])
        if mark is None:
            continue
        for k, on in (
            ("proof_stubbed", "stubbed" in mark),
            ("depends_on_stub", "depends_on_stub" in mark),
        ):
            if on:
                d[k] = True
            else:
                d.pop(k, None)


def resolve_targets(
    targets: list[str],
    snapshot: Path | None,
    all_modules: bool,
    sample: int | None,
    seed: int,
    fetch: bool = True,
) -> tuple[list[str], dict[str, Any]]:
    """-> (target modules, closure). With a snapshot: names resolve against it and texts come from it, and for named
    targets from the live ledger where the snapshot lacks or predates a module (listed in closure["live"]); --all takes
    every ledger module of the snapshot; --sample N picks N random modules that pass the scan (seeded) and keeps their
    closures."""
    if snapshot is None:
        if all_modules or sample:
            raise SystemExit("lean exact: --all and --sample need --from-snapshot")
        files = leanfiles.load_index()
        mods = [_module_of(t, files) for t in targets]
        return mods, closure(mods, files)
    if not snapshot.is_dir():
        raise SystemExit(f"lean exact: no snapshot clone at {snapshot}")
    known = snapshot_modules(snapshot)
    files = live_files()
    live = live_modules(files)
    read = snapshot_reader(snapshot)
    used: set[str] = set()
    if all_modules or sample:
        mods = known
        absent = len(set(live) - set(known))
        if absent:
            print(
                f"lean exact: the snapshot lacks {absent} live ledger modules; --all/--sample leave them out "
                "(name a module to read it from the live ledger)"
            )
    else:
        mods = [_snapshot_target(t, known, live) for t in targets]
        if files:
            read = overlay_reader(read, files, fetch, used)
    cl = closure(mods, [], read=read)
    cl["live"] = used
    if used:
        print(
            f"lean exact: {len(used)} modules read from the live ledger (missing from or newer than the snapshot)"
        )
    if sample:
        pick = random.Random(seed).sample(
            sorted(cl["order"]), min(sample, len(cl["order"]))
        )
        keep = set(pick).union(*(transitive(cl["deps"], m) for m in pick))
        cl = {**cl, "order": [m for m in cl["order"] if m in keep], "skipped": {}}
        mods = sorted(pick)
    return mods, cl


def build(
    targets: list[str],
    max_files: int | None = None,
    snapshot: Path | None = None,
    jobs: int = 1,
    mem_gb: float | None = None,
    peak_mb: int | None = None,
    all_modules: bool = False,
    sample: int | None = None,
    seed: int = 0,
    timeout: int = DEFAULT_TIMEOUT,
    max_footprint_gb: float = DEFAULT_MAX_FOOTPRINT_GB,
    exclude: Sequence[str] = (),
    stub: Sequence[str] = (),
) -> dict[str, Any]:
    t0 = time.time()
    cap_mb = int(max_footprint_gb * 1024)
    # no compile can pass the cap, so one past monster must not block --jobs
    observed = observed_peak_mb()
    peak_need = peak_mb or (min(observed, cap_mb) if cap_mb else observed)
    rss_need = observed_rss_mb() if mem_gb is not None else 0
    refuse = check_memory(jobs, peak_need, available_mb(), mem_gb, rss_need)
    if refuse and jobs > 1:
        raise SystemExit(f"lean exact: refusing to start: {refuse}; use fewer --jobs")
    mods, cl = resolve_targets(targets, snapshot, all_modules, sample, seed)
    cl = apply_stubs(apply_excludes(cl, exclude), stub)
    src, bdir = ledger_dirs()
    order = cl["order"][:max_files] if max_files else cl["order"]
    for line in allowlist_lines({**cl, "order": order}):
        print(line)
    stage(order, cl["texts"], src)
    trans = {m: transitive(cl["deps"], m) for m in order}
    commit = snapshot_commit(snapshot) if snapshot else None
    marks = stub_marks(order, cl["deps"], cl["stubs"])
    live = cl.get("live", set())
    ckpt = Checkpoint(cl["texts"], commit, marks=marks, live=live)

    def on_term(signum: int, frame: object) -> None:
        ckpt.flush()
        for p in list(LIVE):
            kill_children(p)
        raise SystemExit(128 + signum)

    in_main = threading.current_thread() is threading.main_thread()
    previous = signal.signal(signal.SIGTERM, on_term) if in_main else None
    try:
        compiled, failed, records = compile_all(
            order,
            cl["deps"],
            lambda m: compile_module_full(m, src, bdir, trans[m], timeout, cap_mb),
            jobs,
            on_done=ckpt.add,
        )
    finally:
        ckpt.flush()
        if in_main:
            signal.signal(signal.SIGTERM, previous or signal.SIG_DFL)
    skipped = dict(cl["skipped"])
    for m in [m for m, why in failed.items() if why == DEP_TIMEOUT]:
        skipped[m] = [failed.pop(m)]
    old = read_cache()
    have = old.get("modules", {})
    redo = [
        m
        for m in compiled
        if records[m]["rebuilt"] or m not in have or have[m].get("pending_extract")
    ]
    graph: dict[str, Any] = {}
    peak = max([r["peak_mb"] for r in records.values()] or [0])
    if redo:
        graph, pk = extract(redo, bdir)
        peak = max(peak, pk)
    now = datetime.now(timezone.utc).isoformat(timespec="seconds")
    snap = {"path": str(snapshot), "commit": commit} if snapshot else None
    modrec = {
        m: {
            "built_at": now
            if records[m]["rebuilt"]
            else have.get(m, {}).get("built_at", now),
            "source_hash": source_hash(cl["texts"][m]),
            "snapshot_commit": None if m in live else commit,
            # an up-to-date module keeps the timing of the build that compiled it
            **{
                k: records[m][k]
                if records[m]["rebuilt"]
                else have.get(m, {}).get(k, records[m][k])
                for k in ("secs", "peak_mb", "footprint_mb")
            },
        }
        for m in compiled
        if m in redo
    }
    run = {
        "targets": mods if len(mods) <= 200 else [f"<{len(mods)} modules>"],
        "compiled": compiled,
        "failed": failed,
        "skipped": skipped,
        "extracted": redo,
        "modules": modrec,
        "peak_mb": peak,
        "built_at": now,
        "snapshot": snap,
        "jobs": jobs,
        "wall_secs": int(time.time() - t0),
    }
    res = merge_cache(old, run, graph)
    built = {m: marks[m] for m in compiled}
    mark_cache(res, built)
    run["stubs"] = {m: k for m, k in built.items() if k}
    write_cache(res)
    return {
        **res,
        "run": {k: v for k, v in run.items() if k != "modules"} | {"records": records},
    }


def _deps_of(text: str) -> list[str]:
    return [m for m in imports_of(text) if is_ledger(m)]


def _module_of(name: str, files: list[dict[str, Any]]) -> str:
    if re.fullmatch(r"[\w.]+", name) and "." in name and not name.endswith(".lean"):
        return name
    f = leanfiles.resolve(name, files)
    return f["path"].removesuffix(".lean").replace("/", ".")


# ---------------------------------------------------------------- comparison with the text graph
def compare_text(exact: dict[str, Any], text_graph: dict[str, Any]) -> dict[str, Any]:
    """Precision/recall of the source-level edges against the exact ones, on the compiled modules.
    Exact names map to the longest dotted prefix that is a text-graph declaration (Foo.mk -> Foo); edges are kept when
    both ends map, src != dst. Text keys `q@File` are reduced to q."""
    tnodes = text_graph["nodes"]
    qs = {v["q"] for v in tnodes.values()}
    compiled_paths = {module_path(m) for m in exact["compiled"]}

    def norm(n: str) -> str | None:
        parts = n.split(".")
        for k in range(len(parts), 0, -1):
            c = ".".join(parts[:k])
            if c in qs:
                return c
        return None

    ex_edges: set[tuple[str, str]] = set()
    unmapped = 0
    for n, d in exact["nodes"].items():
        s = norm(n)
        if s is None:
            unmapped += 1
            continue
        for u in d["uses"]:
            t = norm(u)
            if t and t != s:
                ex_edges.add((s, t))
    tx_edges: set[tuple[str, str]] = set()
    for k, dsts in text_graph["edges"].items():
        if k not in tnodes or tnodes[k]["path"] not in compiled_paths:
            continue
        s = tnodes[k]["q"]
        for dk in dsts:
            if dk in tnodes and tnodes[dk]["q"] != s:
                tx_edges.add((s, tnodes[dk]["q"]))
    ex_src = {s for s, _ in ex_edges} | {norm(n) for n in exact["nodes"]} - {None}
    tx_edges = {e for e in tx_edges if e[0] in ex_src}
    both = ex_edges & tx_edges
    return {
        "exact_edges": len(ex_edges),
        "text_edges": len(tx_edges),
        "shared": len(both),
        "precision": len(both) / len(tx_edges) if tx_edges else 1.0,
        "recall": len(both) / len(ex_edges) if ex_edges else 1.0,
        "text_only": sorted(tx_edges - ex_edges),
        "exact_only": sorted(ex_edges - tx_edges),
        "unmapped_exact_nodes": unmapped,
    }


def reach(nodes: dict[str, dict[str, Any]], start: set[str]) -> set[str]:
    seen, stack = set(start), list(start)
    while stack:
        for u in nodes.get(stack.pop(), {}).get("uses", []):
            if u in nodes and u not in seen:
                seen.add(u)
                stack.append(u)
    return seen


def module_decls(nodes: dict[str, dict[str, Any]], mod: str) -> set[str]:
    return {n for n, d in nodes.items() if d["module"] == mod}


# ---------------------------------------------------------------- timing report
def _word(w: str) -> re.Pattern[str]:
    return re.compile(rf"(?<![\w'.\[]){w}(?![\w'])")


COSTLY = {
    **{
        w: _word(w)
        for w in (
            "decide",
            "native_decide",
            "norm_num",
            "omega",
            "simp",
            "interval_cases",
            "fin_cases",
        )
    },
    "set_option maxHeartbeats": re.compile(r"set_option\s+maxHeartbeats(?![\w'])"),
}


def slow_report(
    modules: dict[str, dict[str, Any]],
    readers: list[Reader],
    top: int = 10,
    failed: dict[str, str] | None = None,
) -> str:
    """The `top` slowest timed modules of the cache. Source text comes from the first reader whose copy has the
    recorded hash, else the first that has the module at all (marked "source changed"). Modules in `failed` that hit
    the memory cap are listed after them."""
    timed = {m: r for m, r in modules.items() if r.get("secs", 0) > 0}
    capped = [
        f"  {m}: {why}"
        for m, why in sorted((failed or {}).items())
        if why.startswith("memory cap ")
    ]
    if capped:
        capped.insert(0, f"killed by the memory cap ({len(capped)}):")
    stubbed = sorted(m for m, r in modules.items() if r.get("stubbed"))
    if stubbed:
        down = sum(1 for r in modules.values() if r.get("depends_on_stub"))
        capped.append(
            f"stubbed modules ({len(stubbed)}; {down} depend on a stub): {', '.join(stubbed)}"
        )
    if not timed:
        return "\n".join(["lean exact: no timed modules in the cache", *capped])
    ranked = sorted(timed, key=lambda m: (-timed[m]["secs"], m))
    lines = [f"{'secs':>6} {'foot MB':>7} {'lines':>6}  module; counts"]
    for m in ranked[:top]:
        r = timed[m]
        texts = [t for t in (read(m)[0] for read in readers) if t is not None]
        same = [t for t in texts if source_hash(t) == r.get("source_hash")]
        foot = r.get("footprint_mb", -1)
        n, note = "?", " (no source)"
        if texts:
            text = (same or texts)[0]
            code = blank_code(text)
            n = str(len(text.splitlines()))
            found = ((k, len(p.findall(code))) for k, p in COSTLY.items())
            note = "; " + ", ".join(f"{k} {c}" for k, c in found if c)
            note = note.rstrip("; ") + ("" if same else " (source changed)")
        if r.get("stubbed"):
            note += f" [STUBBED {r['stubbed_proofs']} proofs]"
        if r.get("depends_on_stub"):
            note += " [depends on stub]"
        lines.append(f"{r['secs']:6d} {foot:7d} {n:>6}  {m}{note}")
    total = sum(r["secs"] for r in timed.values())
    first = sum(timed[m]["secs"] for m in ranked[:10])
    lines.append(
        f"top 10 of {len(timed)} timed modules: {first} of {total} compile-secs ({100 * first / total:.0f}%)"
    )
    return "\n".join(lines + capped)


# ---------------------------------------------------------------- sandbox self-test
PROBE = """def main : IO Unit := pure ()
#eval show IO Unit from do
  try
    IO.FS.writeFile {outside} "x"
    IO.println "WRITE_OUTSIDE ok"
  catch e => IO.println s!"WRITE_OUTSIDE denied {{e}}"
  try
    IO.FS.writeFile {inside} "x"
    IO.println "WRITE_INSIDE ok"
  catch e => IO.println s!"WRITE_INSIDE denied {{e}}"
  try
    let out ← IO.Process.output {{ cmd := "/usr/bin/curl", args := #["-s", "-m", "3", "-o", "/dev/null", "-w", "%{{http_code}}", {url}] }}
    IO.println s!"NET exit={{out.exitCode}} code={{out.stdout}}"
  catch e => IO.println s!"NET denied {{e}}"
  try
    let out ← IO.Process.output {{ cmd := "/bin/echo", args := #["hi"] }}
    IO.println s!"EXEC ok exit={{out.exitCode}}"
  catch e => IO.println s!"EXEC denied {{e}}"
  try
    let _ ← IO.FS.readFile {secret}
    IO.println "READ ok"
  catch e => IO.println s!"READ denied {{e}}"
"""


def probe_source(outside: Path, inside: Path, url: str, secret: Path) -> str:
    return PROBE.format(
        secret=json.dumps(str(secret)),
        outside=json.dumps(str(outside)),
        inside=json.dumps(str(inside)),
        url=json.dumps(url),
    )


def sandbox_selftest(
    build: Path, outside_dir: Path, url: str, sandbox: bool = True
) -> dict[str, str]:
    """Our own Lean probe tries a write outside `build`, a write inside, a network call (curl), an exec and a read of a
    planted dummy file outside the allowed dirs.
    -> {"write_outside": ..., "write_inside": ..., "net": ..., "exec": ..., "read": ...} (the probe's lines)."""
    build.mkdir(parents=True, exist_ok=True)
    probe = build / "SandboxProbe.lean"
    outside = outside_dir / "sandbox_probe_outside.txt"
    secret = outside_dir / "sandbox_probe_secret.txt"
    secret.write_text("dummy\n")
    probe.write_text(probe_source(outside, build / "inside.txt", url, secret))
    rc, out, _, _ = run_lean(
        [f"--root={build}", str(probe)],
        build,
        "SandboxProbe.lean",
        timeout=120,
        sandbox=sandbox,
    )
    res = {"rc": str(rc)}
    for ln in out.split("\n"):
        for key in ("WRITE_OUTSIDE", "WRITE_INSIDE", "NET", "EXEC", "READ"):
            if ln.startswith(key + " "):
                res[key.lower()] = ln[len(key) + 1 :]
    res["outside_exists"] = str(outside.exists())
    return res


# ---------------------------------------------------------------- CLI
def run_notes(run: dict[str, Any]) -> list[str]:
    """The run summary's extra lines: memory-cap kills, excluded modules, stubs."""
    out = [
        f"  {m}: {why}"
        for m, why in sorted(run["failed"].items())
        if why.startswith("memory cap ")
    ]
    excluded = sorted(m for m, why in run["skipped"].items() if why == ["excluded"])
    if excluded:
        out.append(f"  excluded ({len(excluded)}): {', '.join(excluded[:8])}")
    out += [
        f"  {m}: {why[0]}"
        for m, why in sorted(run["skipped"].items())
        if why[0].startswith("stub: ")
    ]
    marks = run.get("stubs", {})
    stubbed = sorted(m for m, k in marks.items() if "stubbed" in k)
    if stubbed:
        proofs = sum(marks[m]["stubbed_proofs"] for m in stubbed)
        down = sum(1 for k in marks.values() if "depends_on_stub" in k)
        out.append(
            f"  STUBBED: {proofs} proofs replaced by sorry in {len(stubbed)} modules ({', '.join(stubbed[:8])}); "
            f"{down} modules depend on a stub. Not a clean build."
        )
    return out


def cmd_exact(a: argparse.Namespace) -> None:
    snap = Path(a.from_snapshot).expanduser() if a.from_snapshot else None
    if a.slow:
        readers = [snapshot_reader(ledger_dirs()[0])]
        clone = snap or DEFAULT_SNAPSHOT
        if clone.is_dir():
            readers.append(snapshot_reader(clone))
        c = load_exact()
        print(slow_report(c.get("modules", {}), readers, a.top, c.get("failed")))
        return
    if a.action in ("check", "sandbox-test", "build"):
        require_sandbox(a.action)
    if a.action == "check":
        from principia import leancheck

        if len(a.targets) != 1:
            raise SystemExit("lean exact check: give one .lean file")
        raise SystemExit(
            leancheck.check(
                Path(a.targets[0]).expanduser(),
                timeout=a.timeout or leancheck.DEFAULT_TIMEOUT,
                max_footprint_gb=a.max_footprint_gb,
                lines=a.lines,
            )
        )
    if a.action is None:
        raise SystemExit(
            "lean exact: give an action (scan, build, show, ...) or --slow"
        )
    if a.action == "scan":
        if snap is not None:
            t0 = time.time()
            mods, cl = resolve_targets(
                a.targets, snap, a.all, None, 0, fetch=not a.no_fetch
            )
            print(
                f"snapshot {snap} at {snapshot_commit(snap)}: {len(mods)} target modules, "
                f"{len(cl['texts'])} read, scanned in {time.time() - t0:.0f}s"
            )
        else:
            files = leanfiles.load_index()
            cl = closure(
                [_module_of(t, files) for t in a.targets], files, fetch=not a.no_fetch
            )
        print(f"ok {len(cl['order'])}, skipped {len(cl['skipped'])}")
        for line in allowlist_lines(cl):
            print(line)
        print("top skip reasons:")
        for r, n in skip_summary(cl["skipped"]):
            print(f"  {n:6d}  {r}")
        if a.all and not a.verbose:
            return
        print(f"ok ({len(cl['order'])}, dependencies first):")
        for m in cl["order"]:
            print("  " + m)
        print(f"skipped ({len(cl['skipped'])}):")
        for m, r in sorted(cl["skipped"].items()):
            print(f"  {m}: {', '.join(r[:6])}")
        return
    if a.action == "sandbox-test":
        import http.server
        import tempfile
        import threading

        class Quiet(http.server.SimpleHTTPRequestHandler):
            def log_message(self, format: str, *args: Any) -> None:
                pass

        srv = http.server.HTTPServer(("127.0.0.1", 0), Quiet)
        threading.Thread(target=srv.serve_forever, daemon=True).start()
        url = f"http://127.0.0.1:{srv.server_port}/"
        with tempfile.TemporaryDirectory() as td:
            res = {"sandboxed": sandbox_selftest(Path(td) / "build", Path(td), url)}
        with tempfile.TemporaryDirectory() as td:
            res["control"] = sandbox_selftest(
                Path(td) / "build", Path(td), url, sandbox=False
            )
        srv.shutdown()
        srv.server_close()
        print(json.dumps(res, indent=1))
        return
    if a.action == "build":
        r = build(
            a.targets,
            a.max_files,
            snapshot=snap,
            jobs=a.jobs,
            mem_gb=a.mem_gb,
            peak_mb=a.peak_mb,
            all_modules=a.all,
            sample=a.sample,
            seed=a.seed,
            timeout=a.timeout or DEFAULT_TIMEOUT,
            max_footprint_gb=a.max_footprint_gb,
            exclude=a.exclude,
            stub=a.stub,
        )
        run = r["run"]
        recs = run["records"]
        rebuilt = [x for x in recs.values() if x["rebuilt"]]
        print(
            f"lean exact: this run {len(run['compiled'])} compiled ({len(rebuilt)} rebuilt, "
            f"{sum(x['secs'] for x in rebuilt)} compile-secs), {len(run['failed'])} failed, "
            f"{len(run['skipped'])} skipped, {len(run['extracted'])} extracted, wall {run['wall_secs']}s, "
            f"--jobs {a.jobs}; cache now {len(r['compiled'])} modules, {len(r['nodes'])} declarations -> {cache_path()}"
        )
        for line in run_notes(run):
            print(line)
        return
    r = load_exact()
    print(
        f"lean exact: built {r['built_at']}, targets {', '.join(r['targets'])}; {len(r['compiled'])} compiled, "
        f"{len(r['failed'])} failed, {len(r['skipped'])} skipped; {len(r['nodes'])} declarations; peak {r['peak_mb']} MB"
    )
    for m, why in sorted(r["skipped"].items()):
        print(f"  skipped {m}: {', '.join(why[:6])}")
    for m, why in sorted(r["failed"].items()):
        print(f"  failed {m}: {why.splitlines()[-1] if why else ''}")


def add_parser(sub: Any) -> None:
    x = sub.add_parser(
        "exact", help="exact dependencies from a local, sandboxed Lean build (#411)"
    )
    x.add_argument(
        "action",
        nargs="?",
        choices=["scan", "check", "sandbox-test", "build", "show"],
    )
    x.add_argument(
        "--lines", type=int, default=60, help="check: lines of Lean messages shown"
    )
    x.add_argument(
        "--slow", action="store_true", help="the slowest compiled modules in the cache"
    )
    x.add_argument("--top", type=int, default=10, help="--slow: how many modules")
    x.add_argument(
        "--timeout",
        type=int,
        default=None,
        help=f"build: seconds per module before it is killed (default {DEFAULT_TIMEOUT}; check: 600)",
    )
    x.add_argument(
        "--max-footprint-gb",
        type=float,
        default=DEFAULT_MAX_FOOTPRINT_GB,
        help="build: kill a compile whose private footprint passes this (default %(default)s, 0 = none)",
    )
    x.add_argument(
        "--exclude",
        action="append",
        default=[],
        metavar="GLOB",
        help="build: skip matching module names and their users (repeatable)",
    )
    x.add_argument(
        "--stub",
        action="append",
        default=[],
        metavar="GLOB",
        help="build: compile matching modules with theorem/lemma proofs replaced by sorry (repeatable)",
    )
    x.add_argument("targets", nargs="*")
    x.add_argument("--max-files", type=int, default=None)
    x.add_argument(
        "--no-fetch", action="store_true", help="scan: do not download missing imports"
    )
    x.add_argument(
        "--from-snapshot",
        nargs="?",
        const=str(DEFAULT_SNAPSHOT),
        default=None,
        metavar="PATH",
        help="read module texts from a ledger snapshot clone, named targets falling back to the live ledger "
        f"(data only; default {DEFAULT_SNAPSHOT})",
    )
    x.add_argument(
        "--all", action="store_true", help="every ledger module of the snapshot"
    )
    x.add_argument(
        "--sample",
        type=int,
        default=None,
        help="build: N random passing snapshot modules (+ closures)",
    )
    x.add_argument("--seed", type=int, default=0)
    x.add_argument(
        "--jobs",
        type=int,
        default=1,
        help="build: compile up to N independent modules at once",
    )
    x.add_argument(
        "--mem-gb",
        type=float,
        default=None,
        help="build: refuse when jobs x peak RSS exceeds this budget (match ./p jobs --mem-gb)",
    )
    x.add_argument(
        "--peak-mb",
        type=int,
        default=None,
        help="build: per-compile memory for the check (default: observed)",
    )
    x.add_argument(
        "--verbose", action="store_true", help="scan --all: list every module"
    )
    x.set_defaults(fn=cmd_exact)


# ---------------------------------------------------------------- `lean deps --exact` queries
def select_exact(nodes: dict[str, dict[str, Any]], spec: str) -> set[str]:
    """A module (Collatz.X.Y), a file stem (all its declarations), a declaration (qualified or unique suffix), or a
    comma-separated list of those."""
    out: set[str] = set()
    mods = {d["module"] for d in nodes.values()}
    for part in (p.strip() for p in spec.split(",") if p.strip()):
        stem_mods = [m for m in mods if m == part or m.endswith("." + part)]
        if len(stem_mods) == 1:
            out |= module_decls(nodes, stem_mods[0])
        elif part in nodes:
            out.add(part)
        else:
            hits = [n for n in nodes if n.endswith("." + part)]
            if len(hits) != 1:
                raise SystemExit(
                    f"lean deps --exact: {part!r} matches {len(hits)} declarations"
                    + (
                        ": " + ", ".join(sorted(hits)[:10])
                        if hits
                        else " (not in the exact graph)"
                    )
                )
            out.add(hits[0])
    return out


def cmd_deps_exact(a: argparse.Namespace) -> None:
    r = load_exact()
    nodes: dict[str, dict[str, Any]] = r["nodes"]
    print(
        f"# exact graph (Lean {r['lean']}, built {r['built_at']}): {len(r['compiled'])} modules, {len(nodes)} declarations"
    )
    stubbed = {d["module"] for d in nodes.values() if d.get("proof_stubbed")}
    down = {d["module"] for d in nodes.values() if d.get("depends_on_stub")}
    if stubbed or down:
        print(
            f"# NOT CLEAN: {len(stubbed)} modules have stubbed proofs (their uses cover statements only), "
            f"{len(down)} depend on a stub"
        )

    def tag(n: str) -> str:
        d = nodes.get(n, {})
        if d.get("proof_stubbed"):
            return " [proof stubbed]"
        return " [depends on a stub]" if d.get("depends_on_stub") else ""

    if a.vs_text:
        from principia import leandeps

        c = compare_text(r, leandeps.load_graph())
        print(
            f"text-level edges vs exact on the compiled files: precision {c['precision']:.3f} "
            f"({c['shared']}/{c['text_edges']} text edges are real), recall {c['recall']:.3f} "
            f"({c['shared']}/{c['exact_edges']} exact edges found); {c['unmapped_exact_nodes']} exact declarations "
            "have no text-level node (auto-generated or unparsed)"
        )
        for title, es in (
            ("text only (false edges)", c["text_only"]),
            ("exact only (missed)", c["exact_only"]),
        ):
            print(f"\n{title} ({len(es)}):")
            for s, t in es[: a.max]:
                print(f"  {s} -> {t}")
        return
    if a.compare:
        sa, sb = select_exact(nodes, a.compare[0]), select_exact(nodes, a.compare[1])
        ra, rb = reach(nodes, sa), reach(nodes, sb)
        shared = sorted(ra & rb)
        print(
            f"A = {a.compare[0]}: {len(ra)} in its transitive core; B = {a.compare[1]}: {len(rb)}"
        )
        print(
            f"shared {len(shared)}, jaccard {len(shared) / max(1, len(ra | rb)):.3f}; Mathlib constants used directly: "
            f"A {sum(nodes[n]['mathlib'] for n in sa)}, B {sum(nodes[n]['mathlib'] for n in sb)}"
        )
        for n in shared[: a.max]:
            print(f"  {n}  ({nodes[n]['kind']}, {nodes[n]['module']}){tag(n)}")
        return
    if a.stats or not a.decl:
        print(
            f"{sum(len(d['uses']) for d in nodes.values())} edges; skipped modules {len(r['skipped'])}"
        )
        return
    start = select_exact(nodes, a.decl)
    if a.rdeps:
        users = {n for n, d in nodes.items() if set(d["uses"]) & start}
        print(f"direct users of {a.decl}: {len(users)}")
        for n in sorted(users)[: a.max]:
            print("  " + n + tag(n))
        return
    for n in sorted(start)[: a.max]:
        d = nodes[n]
        print(
            f"{n}  ({d['kind']}, {d['module']}; {d['mathlib']} Mathlib/core constants){tag(n)}"
        )
        for u in d["uses"]:
            print("  -> " + u + tag(u))
