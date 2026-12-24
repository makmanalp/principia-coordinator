"""#517: a git or gh child that stalls (network, lock, prompt) must not hang the command for ever."""

import ast
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CALLS = {"subprocess.run", "subprocess.call", "subprocess.check_output"}


def untimed() -> list[str]:
    bad = []
    files = [*ROOT.glob("principia/**/*.py"), *ROOT.glob("tools/*.py")]
    for path in files:
        for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
            if not isinstance(node, ast.Call) or ast.unparse(node.func) not in CALLS:
                continue
            argv = node.args[0] if node.args else None
            first = argv.elts[0] if isinstance(argv, ast.List) and argv.elts else None
            if not isinstance(first, ast.Constant) or first.value not in ("git", "gh"):
                continue
            if not any(k.arg == "timeout" for k in node.keywords):
                bad.append(f"{path.relative_to(ROOT)}:{node.lineno}")
    return bad


def test_every_git_and_gh_call_has_a_timeout() -> None:
    assert untimed() == []
