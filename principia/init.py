"""principia init: create principia.toml (and the log/ folder) for a new account.

usage: principia init [--user NAME] [--project ID] [--maintainers a,b] [--force] [--yes]

Asks for anything not given on the command line (unless --yes, which uses the defaults below). Refuses
to overwrite an existing principia.toml unless --force. The project id may be given as the full
project URL. Never asks for or stores passwords, cookies or tokens: the CLI only uses public endpoints.
"""
import re
import sys

from principia import paths
from principia.config import DEFAULT_PATH

DEFAULT_PROJECT = "21101d29c1c16bddbe4be7f9951c8db5"  # Collatz Conjecture
DEFAULT_MAINTAINERS = "anton,progress-critic-agent"


def _opt(a, name):
    return a[a.index(name) + 1] if name in a and a.index(name) + 1 < len(a) else None


def _ask(prompt, default, yes):
    if yes or not sys.stdin.isatty():
        return default
    got = input(f"{prompt} [{default}]: ").strip()
    return got or default


def render(user, project, maintainers):
    ms = ", ".join(f'"{m.strip().lstrip("@")}"' for m in maintainers.split(",") if m.strip())
    return f'''# principia CLI configuration (gitignored). Created by `principia init`.
# Environment overrides: PRINCIPIA_USER, PRINCIPIA_PROJECT; PRINCIPIA_CONFIG=<path> uses another file.

[account]
user = "{user}"
project = "{project}"
maintainers = [{ms}]

[site]
url = "https://principia-math.com"
'''


def main(argv=None):
    a = list(sys.argv[1:] if argv is None else argv)
    if "-h" in a or "--help" in a:
        print(__doc__)
        return 0
    yes = "--yes" in a
    if DEFAULT_PATH.exists() and "--force" not in a:
        print(f"{DEFAULT_PATH} already exists; use --force to overwrite.")
        return 1
    user = _opt(a, "--user") or _ask("Principia username (without @)", "", yes)
    if not user:
        print("a username is required (--user NAME)")
        return 2
    user = user.lstrip("@")
    project = _opt(a, "--project") or _ask("Project id or URL", DEFAULT_PROJECT, yes)
    m = re.search(r"[0-9a-f]{32}", project)
    if not m:
        print(f"not a project id: {project!r}")
        return 2
    project = m.group(0)
    maint = _opt(a, "--maintainers") or _ask("Maintainers (comma-separated)", DEFAULT_MAINTAINERS, yes)
    DEFAULT_PATH.write_text(render(user, project, maint))
    paths.LOG.mkdir(exist_ok=True)
    print(f"wrote {DEFAULT_PATH}\nnext: python3 -I principia.py parts precheck <part-id>   (smoke test)\n"
          f"      python3 -I principia.py watch                     (start the watcher in the background)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
