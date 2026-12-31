"""Front doors (backlog #377): `./p eval|index|search|fetch|dev`, thin wrappers over the existing scripts and commands.

Nothing moves: the tools/ scripts keep their paths and flags; unknown flags pass straight through to them.
"""

from __future__ import annotations

import importlib.util
import os
import re
import subprocess
import sys
from types import ModuleType

from principia import paths
from principia.registry import command


def _tool(name: str) -> ModuleType:
    """Import tools/<name>.py by path (tools/ is not a package; the module is loaded fresh each call)."""
    path = paths.TOOLS / f"{name}.py"
    spec = importlib.util.spec_from_file_location(f"_tool_{name}", path)
    assert spec and spec.loader
    mod = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = mod
    spec.loader.exec_module(mod)
    return mod


def _rc(v: object) -> int:
    return v if isinstance(v, int) else 0


def _cli_run(module: str, argv: list[str]) -> int:
    from principia import cli

    return cli.run(module, argv)


# ---------------------------------------------------------------- eval


@command(
    "eval lit",
    help="search-quality eval over tests/eval/lit_queries.jsonl (tools/lit_eval.py; flags pass through)",
    example="./p eval lit --scope local --show-misses",
    passthrough_help=True,
)
def eval_lit(argv: list[str]) -> int:
    return _rc(_tool("lit_eval").main(argv))


@command(
    "eval check",
    help="no eval row may drop vs tests/eval/lit_baseline.json (= lit_eval.py --check)",
    example="./p eval check --quick",
    passthrough_help=True,
)
def eval_check(argv: list[str]) -> int:
    return _rc(_tool("lit_eval").main(["--check", *argv]))


@command(
    "eval baseline",
    help="refresh the baseline after a full offline run (= lit_eval.py --update-baseline)",
    example="./p eval baseline",
    passthrough_help=True,
)
def eval_baseline(argv: list[str]) -> int:
    return _rc(_tool("lit_eval").main(["--update-baseline", *argv]))


@command(
    "eval prior",
    help="prior-sweep scoring vs hand judgements (tools/prior_eval.py)",
    example="./p eval prior --show-lost",
    passthrough_help=True,
)
def eval_prior(argv: list[str]) -> int:
    return _rc(_tool("prior_eval").main(argv))


@command(
    "eval judge",
    help="eval v2: sample | pool | run | report | compare ... (tools/lit_eval2.py)",
    example="./p eval judge report RUN.json",
    passthrough_help=True,
)
def eval_judge(argv: list[str]) -> int:
    return _rc(_tool("lit_eval2").main(argv))


# ---------------------------------------------------------------- index


@command(
    "index build",
    help="build / refresh the unified index (= lit index --build)",
    example="./p index build --only notes",
)
def index_build(argv: list[str]) -> int:
    return _cli_run("lit", ["index", "--build", *argv])


@command(
    "index stats",
    help="record counts by source/kind (= lit index --stats)",
    example="./p index stats --json",
)
def index_stats(argv: list[str]) -> int:
    return _cli_run("lit", ["index", "--stats", *argv])


@command(
    "index publish",
    help="publish the public snapshot as the index-latest release (tools/publish_index.sh)",
    example="./p index publish",
)
def index_publish(argv: list[str]) -> int:
    return subprocess.call(["bash", str(paths.TOOLS / "publish_index.sh"), *argv])


@command(
    "index db",
    help="build a SQLite database from the public snapshot (principia/litkit/snapshot_db.py)",
    example="./p index db -o unified_public.sqlite",
    passthrough_help=True,
)
def index_db(argv: list[str]) -> int:
    from principia.litkit import snapshot_db

    return _rc(snapshot_db.main(argv))


# ---------------------------------------------------------------- search, fetch


@command(
    "search",
    help="literature search, local index + fast live sources (exactly `lit all`)",
    example="./p search 'stopping time distribution' --n 10",
    passthrough_help=True,
)
def search(argv: list[str]) -> int:
    if "-h" in argv or "--help" in argv:  # same text as `./p lit --help`
        from principia import cli

        return cli.show_help("lit", [])
    return _cli_run("lit", ["all", *argv])


_PART = re.compile(r"^(m|lean|think)-[0-9a-z]+$")


@command(
    "fetch",
    help="get one thing by id: n-<note>, m-/lean-/think-<part>, lean:<stem>; doi:/arxiv: say how to add",
    example="./p fetch n-abc123",
)
def fetch(argv: list[str]) -> int:
    if not argv or argv[0].startswith("-"):
        print(
            "usage: ./p fetch <n-id | m-id | lean:<stem> | doi:… | arxiv:… | rst:…> [args]",
            file=sys.stderr,
        )
        return 2
    ident, rest = argv[0], argv[1:]
    if re.match(r"^n-[0-9a-z]+$", ident):
        return _cli_run("notefetch", ["note", ident, *rest])
    if _PART.match(ident):
        return _cli_run("precheck", ["--show", ident, *rest])
    if ident.startswith("lean:"):
        return _cli_run("leanfiles", ["get", ident[5:], *rest])
    if ident.startswith(("arxiv:", "doi:")):
        print(
            f"{ident}: not fetched. To add it to the local corpus: ./p corpus seed {ident.split(':', 1)[1]}\n"
            "(with a PDF in hand: ./p lib add <key> <pdf>)"
        )
        return 0
    if ident.startswith("rst:"):
        print(
            f"{ident}: fetching rStation records is not yet supported by ./p fetch (backlog #377).",
            file=sys.stderr,
        )
        return 2
    print(
        f"fetch: unrecognised id {ident!r} (expected n-…, m-…, lean-…, think-…, lean:<stem>, doi:, arxiv:, rst:)",
        file=sys.stderr,
    )
    return 2


# ---------------------------------------------------------------- dev


def _python() -> str:
    venv = paths.ROOT / ".venv" / "bin" / "python"
    return str(venv) if venv.exists() else sys.executable


def _tool_bin(name: str) -> list[str]:
    exe = paths.ROOT / ".venv" / "bin" / name
    return [str(exe)] if exe.exists() else [name]


@command(
    "dev test",
    help="the merge-gate pytest run: pytest -q -n 4 (never -n auto; CPU is shared)",
    example="./p dev test -k cli_contract",
)
def dev_test(argv: list[str]) -> int:
    for i, a in enumerate(argv):
        if a == "auto" and i and argv[i - 1] == "-n" or a == "-n=auto" or a == "-nauto":
            print(
                "dev test: -n auto is refused (shared CPU); the gate uses -n 4",
                file=sys.stderr,
            )
            return 2
    n = (
        []
        if any(a == "-n" or a.startswith("-n") and a[2:].isdigit() for a in argv)
        else ["-n", "4"]
    )
    return subprocess.call([_python(), "-m", "pytest", "-q", *n, *argv], cwd=paths.ROOT)


@command(
    "dev lint",
    help="ruff check (repo, or the given files) and ty check principia/litkit",
    example="./p dev lint principia/frontdoor.py",
)
def dev_lint(argv: list[str]) -> int:
    rc = subprocess.call([*_tool_bin("ruff"), "check", *argv], cwd=paths.ROOT)
    if not argv:
        rc |= subprocess.call(
            [*_tool_bin("ty"), "check", "principia/litkit"], cwd=paths.ROOT
        )
    else:
        files = [f for f in argv if f.endswith(".py")]
        if files:
            rc |= subprocess.call([*_tool_bin("ty"), "check", *files], cwd=paths.ROOT)
    return 1 if rc else 0


@command(
    "dev hooks",
    help="install the pre-commit hook (tools/install_hooks.sh)",
    example="./p dev hooks",
)
def dev_hooks(argv: list[str]) -> int:
    return subprocess.call(
        ["bash", str(paths.TOOLS / "install_hooks.sh"), *argv],
        cwd=paths.ROOT,
        env=os.environ,
    )


# ---------------------------------------------------------------- browser


@command(
    "browser path",
    help="print the headless browser used for page checks",
    example="./p browser path",
)
def browser_path(argv: list[str]) -> int:
    from principia import browser

    return browser.main(["path", *argv])


@command(
    "browser shot",
    help="screenshot a URL or file, 1280x720, throwaway profile",
    example="./p browser shot work/viz-ideas/index.html /tmp/shot.png",
    passthrough_help=True,
)
def browser_shot(argv: list[str]) -> int:
    from principia import browser

    return browser.main(["shot", *argv])


# ---------------------------------------------------------------- threads


@command(
    "threads extract",
    help="fruitful lines of work (notes, parts, Lean landings that built on each other) from local KG data",
    example="./p threads extract --print --top 10",
    passthrough_help=True,
)
def threads_extract(argv: list[str]) -> int:
    from principia import threads

    return threads.main(["extract", *argv])


# ---------------------------------------------------------------- farmhand


@command(
    "farmhand search",
    help="Farmhand's ranking on a local web build (site/engine.js under node; the eval's web scope)",
    example="./p farmhand search Terras --json",
    passthrough_help=True,
)
def farmhand_search(argv: list[str]) -> int:
    from principia import webquery

    return webquery.main_search(argv)


@command(
    "farmhand build",
    help="build the local web index ./p farmhand search reads (= lit index --export-web work/corpus/web)",
    example="./p farmhand build --from-snapshot unified_public.jsonl.gz",
    passthrough_help=True,
)
def farmhand_build(argv: list[str]) -> int:
    from principia import webquery

    return webquery.main_build(argv)


@command(
    "farmhand deploy",
    help="publish site/ to the export checkout's gh-pages (guards: committed, tests green, no foreign commits); --dry-run first",
    example="./p farmhand deploy --dry-run",
    passthrough_help=True,
)
def farmhand_deploy(argv: list[str]) -> int:
    from principia import farmhand_deploy as fd

    return fd.main(argv)


# ---------------------------------------------------------------- chores


@command(
    "chores",
    help="the whole refresh cycle (notes, papers, library, github, index, eval, publish, site, graph, prior), resumable",
    example="./p chores --dry-run",
    passthrough_help=True,
)
def chores(argv: list[str]) -> int:
    from principia import chores as ch

    return ch.main(argv)


# ---------------------------------------------------------------- data (move the local data to a new machine)


@command(
    "data pack",
    help="tar the gitignored inputs of the nightly with a verified manifest (--out DIR); no secrets",
    example="./p data pack --out /tmp/handover",
    passthrough_help=True,
)
def data_pack(argv: list[str]) -> int:
    from principia import datapack

    return datapack.main(["pack", *argv])


@command(
    "data unpack",
    help="extract a data pack, verify every file against its manifest, then move it into place",
    example="./p data unpack principia-data.tar.zst",
    passthrough_help=True,
)
def data_unpack(argv: list[str]) -> int:
    from principia import datapack

    return datapack.main(["unpack", *argv])


@command(
    "data status",
    help="on-disk counts of every input entry (what `./p chores --doctor` compares)",
    example="./p data status",
    passthrough_help=True,
)
def data_status(argv: list[str]) -> int:
    from principia import datapack

    return datapack.main(["status", *argv])


@command(
    "data split",
    help="cut an existing data pack into numbered parts (--size 95M) with a checksummed .parts.json",
    example="./p data split principia-data.tar.zst --size 95M",
    passthrough_help=True,
)
def data_split(argv: list[str]) -> int:
    from principia import datapack

    return datapack.main(["split", *argv])


@command(
    "data fetch",
    help="download a data pack (whole or split) from a dir, an http(s) URL or gh-release:OWNER/REPO@TAG",
    example="./p data fetch --from gh-release:owner/repo@data-2026-12-31 --out /tmp/pack",
    passthrough_help=True,
)
def data_fetch(argv: list[str]) -> int:
    from principia import datapack

    return datapack.main(["fetch", *argv])


@command(
    "data publish",
    help="pack and upload as a release on the private GitHub repo (gh api), prune old data-* releases; --dry-run first",
    example="./p data publish --dry-run",
    passthrough_help=True,
)
def data_publish(argv: list[str]) -> int:
    from principia import datapack

    return datapack.main(["publish", *argv])
