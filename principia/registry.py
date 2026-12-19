"""Command registry for `./p`: every command declares itself once (name, help, example, handler).

    @command("eval check", help="...", example="./p eval check --quick")
    def eval_check(argv: list[str]) -> int: ...

`resolve(argv)` picks the longest registered name that prefixes argv ("eval check --quick" -> "eval check", rest
["--quick"]). A command with no handler (`handler=None`) is dispatched by the legacy table in principia/cli.py; it is
registered so `./p help`, `./p <group> --help` and the contract test (tests/test_cli_contract.py) know it.
Stdlib only; entries are loaded from principia/commands.py (existing commands) and principia/frontdoor.py (groups).
"""

from __future__ import annotations

import dataclasses
from collections.abc import Callable

Handler = Callable[[list[str]], int]


@dataclasses.dataclass(frozen=True)
class Command:
    name: str  # "backlog" or "eval check"
    help: str  # one line
    example: str  # one runnable example line
    handler: Handler | None = None  # None: dispatched by the legacy table in cli.py
    passthrough_help: bool = False  # `--help` goes to the handler (it wraps a tool with its own argparse help)

    @property
    def group(self) -> str:
        return self.name.split()[0]

    @property
    def verb(self) -> str:
        parts = self.name.split()
        return parts[1] if len(parts) > 1 else ""


REGISTRY: dict[str, Command] = {}


def register(cmd: Command) -> Command:
    if cmd.name in REGISTRY:
        raise ValueError(f"command {cmd.name!r} registered twice")
    REGISTRY[cmd.name] = cmd
    return cmd


def command(
    name: str, *, help: str, example: str, passthrough_help: bool = False
) -> Callable[[Handler], Handler]:
    """Decorator form: register `fn(argv) -> int` under `name`."""

    def deco(fn: Handler) -> Handler:
        register(Command(name, help, example, fn, passthrough_help))
        return fn

    return deco


def declare(name: str, help: str, example: str) -> Command:
    """Register a command the legacy table dispatches (no behaviour change)."""
    return register(Command(name, help, example, None))


def load() -> None:
    """Import the modules that register commands (idempotent)."""
    from principia import commands, frontdoor  # noqa: F401


def resolve(argv: list[str]) -> tuple[Command | None, list[str]]:
    """Longest registered name that prefixes argv -> (command, remaining args); (None, argv) if none."""
    load()
    for k in (2, 1):
        if len(argv) >= k:
            c = REGISTRY.get(" ".join(argv[:k]))
            if c:
                return c, argv[k:]
    return None, argv


def groups() -> dict[str, list[Command]]:
    load()
    out: dict[str, list[Command]] = {}
    for c in REGISTRY.values():
        out.setdefault(c.group, []).append(c)
    return out


def verbs(group: str) -> list[str]:
    """Registered verbs of a group ("eval" -> ["lit", "prior", ...]); [] when the group takes free arguments."""
    g = groups().get(group, [])
    if any(not c.verb for c in g):  # a bare entry: the group takes its own arguments
        return []
    return [c.verb for c in g]


def list_help() -> str:
    """`./p help`: one line per group with one example."""
    lines = [
        "usage: ./p <command> [args...]      ./p <group> --help lists a group's verbs; ./p help --all = the long list",
        "",
    ]
    for g, cmds in sorted(groups().items()):
        if g.startswith("_"):
            continue
        first = next((c for c in cmds if not c.verb), cmds[0])
        names = (
            ""
            if not any(c.verb for c in cmds)
            else "  [" + "|".join(c.verb for c in cmds if c.verb) + "]"
        )
        lines.append(f"  {g:<10} {first.help}{names}")
        lines.append(f"  {'':<10}   e.g. {first.example}")
    return "\n".join(lines) + "\n"


def group_help(group: str) -> str:
    cmds = groups().get(group, [])
    lines = [f"usage: ./p {group} <verb> [args...]", ""]
    for c in cmds:
        lines.append(f"  {c.name:<16} {c.help}")
        lines.append(f"  {'':<16}   e.g. {c.example}")
    return "\n".join(lines) + "\n"
