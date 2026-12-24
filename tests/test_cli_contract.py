"""CLI contract (backlog #377): every registered command answers --help, and every `./p ...` line in the docs names a real group/verb."""

from __future__ import annotations

import io
import pathlib
import re
from contextlib import redirect_stderr, redirect_stdout

import pytest

from principia import cli, registry

ROOT = pathlib.Path(__file__).resolve().parent.parent
DOC_FILES = [
    *(
        ROOT / n
        for n in (
            "AGENTS.md",
            "WORKER.md",
            "COORDINATOR.md",
            "skills/principia-cli/SKILL.md",
            "skills/lean/SKILL.md",
        )
    ),
    *sorted((ROOT / "docs").glob("*.md")),
    *sorted((ROOT / ".claude" / "agents").glob("*.md")),
]

# `./p <group>` mentions in docs with no such command yet (real gaps, not typos). Each: group -> why.
KNOWN_MISSING: dict[str, str] = {}

registry.load()
CMDS = sorted(registry.REGISTRY)


def _help(argv: list[str]) -> tuple[int, str]:
    out, err = io.StringIO(), io.StringIO()
    with redirect_stdout(out), redirect_stderr(err):
        try:
            cli.main(argv)
            rc = 0
        except SystemExit as e:
            rc = e.code if isinstance(e.code, int) else 1
    return rc, out.getvalue() + err.getvalue()


@pytest.mark.parametrize("name", [n for n in CMDS if not n.startswith("_")])
def test_every_command_answers_help(name: str) -> None:
    rc, text = _help([*name.split(), "--help"])
    assert rc == 0, f"./p {name} --help exited {rc}: {text[:200]}"
    assert text.strip(), f"./p {name} --help printed nothing"


def test_help_lists_every_group() -> None:
    text = registry.list_help()
    for g in registry.groups():
        if not g.startswith("_"):
            assert f"  {g} " in text


def test_every_command_has_help_and_example() -> None:
    for c in registry.REGISTRY.values():
        assert c.help and c.example.startswith("./p "), c.name
        assert c.example.split()[1] == c.group, (
            f"example of {c.name!r} should start with ./p {c.group}"
        )


_WORD = re.compile(r"[a-z][a-z_-]*")


def doc_commands() -> list[tuple[str, int, str, str]]:
    """(file, line, group, verb-or-'') for each `./p <word> [<word>]` in the docs (placeholders and flags end the match)."""
    out = []
    for f in DOC_FILES:
        if not f.exists():
            continue
        for i, line in enumerate(f.read_text().splitlines(), 1):
            for m in re.finditer(
                r"(?<![\w/.])\./p\s+([^\s`'\"|)]+)(?:\s+([^\s`'\"|)]+))?", line
            ):
                g, v = m.group(1), m.group(2) or ""
                if not re.fullmatch(r"[a-z_]+", g):
                    continue
                out.append(
                    (f.name, i, g, v if re.fullmatch(r"[a-z][a-z-]*", v) else "")
                )
    return out


def test_doc_command_lines_exist() -> None:
    groups = registry.groups()
    bad = []
    for fname, i, g, v in doc_commands():
        if g in KNOWN_MISSING:
            continue
        if g not in groups:
            bad.append(f"{fname}:{i}: ./p {g}")
        elif v and (vs := registry.verbs(g)) and v not in vs:
            bad.append(f"{fname}:{i}: ./p {g} {v} (verbs: {', '.join(vs)})")
    assert not bad, "docs name commands that do not exist:\n" + "\n".join(bad[:40])


def test_known_missing_still_missing() -> None:
    for g in KNOWN_MISSING:
        assert g not in registry.groups(), f"{g} exists now: drop it from KNOWN_MISSING"


def test_dispatch_covers_registry() -> None:
    """Every registered legacy name is one the legacy table in cli.py really dispatches."""
    for c in registry.REGISTRY.values():
        if c.handler is None and not c.verb:
            assert c.group in cli.SIMPLE or c.group in {
                "help",
                "parts",
                "lib",
                "checkpoint",
                "pub",
                "pubsync",
            }, c.name


def test_front_doors_dispatch(monkeypatch: pytest.MonkeyPatch) -> None:
    from principia import frontdoor

    calls: list[tuple[str, list[str]]] = []
    monkeypatch.setattr(frontdoor, "_cli_run", lambda m, a: calls.append((m, a)) or 0)
    assert frontdoor.search(["collatz", "--n", "3"]) == 0
    assert frontdoor.fetch(["n-abc123"]) == 0
    assert frontdoor.fetch(["m-baf45dc8b1e9"]) == 0
    assert frontdoor.fetch(["lean:Foo"]) == 0
    assert frontdoor.index_build(["--only", "notes"]) == 0
    assert calls == [
        ("lit", ["all", "collatz", "--n", "3"]),
        ("notefetch", ["note", "n-abc123"]),
        ("precheck", ["--show", "m-baf45dc8b1e9"]),
        ("leanfiles", ["get", "Foo"]),
        ("lit", ["index", "--build", "--only", "notes"]),
    ]


def test_fetch_unsupported_ids(capsys: pytest.CaptureFixture[str]) -> None:
    from principia import frontdoor

    assert frontdoor.fetch(["rst:collatz_181"]) == 2
    assert "#377" in capsys.readouterr().err
    assert frontdoor.fetch(["bogus"]) == 2
    assert frontdoor.fetch(["arxiv:1234.5678"]) == 0
    assert "corpus seed" in capsys.readouterr().out


def test_dev_test_refuses_auto() -> None:
    from principia import frontdoor

    assert frontdoor.dev_test(["-n", "auto"]) == 2
    assert frontdoor.dev_test(["-nauto"]) == 2


def test_eval_wrappers_pass_flags(monkeypatch: pytest.MonkeyPatch) -> None:
    from principia import frontdoor

    seen: list[tuple[str, list[str]]] = []

    class Fake:
        def __init__(self, name: str) -> None:
            self.name = name

        def main(self, argv: list[str]) -> int:
            seen.append((self.name, argv))
            return 0

    monkeypatch.setattr(frontdoor, "_tool", lambda n: Fake(n))
    frontdoor.eval_check(["--quick"])
    frontdoor.eval_baseline([])
    frontdoor.eval_lit(["--scope", "local"])
    frontdoor.eval_prior(["--show-lost"])
    frontdoor.eval_judge(["report", "r.json"])
    assert seen == [
        ("lit_eval", ["--check", "--quick"]),
        ("lit_eval", ["--update-baseline"]),
        ("lit_eval", ["--scope", "local"]),
        ("prior_eval", ["--show-lost"]),
        ("lit_eval2", ["report", "r.json"]),
    ]
