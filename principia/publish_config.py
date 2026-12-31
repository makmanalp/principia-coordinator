"""Where the public copies live: the one table of publishing identity (handover blocker 4, 31 Dec review).

Every name an operator would change to publish from somewhere else is here, and nowhere else:

  repo       GitHub repo of the public code and the snapshot releases (owner/name)
  pages_url  GitHub Pages of that repo (llms.txt, the schema doc linked from the web database)
  site_url   the live Farmhand site (farmhand deploy polls it)
  hf_repo    the Hugging Face dataset (owner/name); site/config.js reads the database from it

Override order: environment (PRINCIPIA_PUBLISH_REPO, PRINCIPIA_PUBLISH_PAGES_URL, PRINCIPIA_PUBLISH_SITE_URL,
PRINCIPIA_PUBLISH_HF_REPO), then principia.toml [publish] (same keys), then the defaults below. Only the [publish]
table is read; nothing else in principia.toml is looked at or printed.

Shell scripts: `python3 -m principia.publish_config get repo` prints one value; `show` prints the table and where each
value came from. site/config.js is static: a test keeps its hf_repo in step with the default here, and farmhand deploy
refuses when an override differs from what the page reads.
"""

from __future__ import annotations

import pathlib
import sys
import tomllib

from principia import flags, paths

DEFAULTS: dict[str, str] = {
    "repo": "makmanalp/principia-coordinator",
    "pages_url": "https://makmanalp.github.io/principia-coordinator",
    "site_url": "https://farmhand.akmanalp.com",
    "hf_repo": "principia-math/collatz-knowledge-graph",
}
ENV: dict[str, str] = {  # spelled out: tests/test_flags.py finds every name in the code
    "repo": "PRINCIPIA_PUBLISH_REPO",
    "pages_url": "PRINCIPIA_PUBLISH_PAGES_URL",
    "site_url": "PRINCIPIA_PUBLISH_SITE_URL",
    "hf_repo": "PRINCIPIA_PUBLISH_HF_REPO",
}


def _toml_table(path: pathlib.Path | None = None) -> dict[str, str]:
    """principia.toml's [publish] table, only its known string keys (absent or unreadable file: {})."""
    p = path if path is not None else paths.data_path("config", quiet=True)
    try:
        with open(p, "rb") as f:
            table = tomllib.load(f).get("publish", {})
    except (OSError, tomllib.TOMLDecodeError):
        return {}
    if not isinstance(table, dict):
        return {}
    return {
        k: v for k, v in table.items() if k in DEFAULTS and isinstance(v, str) and v
    }


def resolve(path: pathlib.Path | None = None) -> dict[str, tuple[str, str]]:
    """key -> (value, source) with source "env", "principia.toml" or "default"."""
    table = _toml_table(path)
    out: dict[str, tuple[str, str]] = {}
    for k, default in DEFAULTS.items():
        env = flags.get(ENV[k])
        if env:
            out[k] = (env, "env")
        elif k in table:
            out[k] = (table[k], "principia.toml")
        else:
            out[k] = (default, "default")
    return out


def get(key: str, path: pathlib.Path | None = None) -> str:
    """One value (KeyError for an unknown key). URLs come back without a trailing slash."""
    if key not in DEFAULTS:
        raise KeyError(key)
    v = resolve(path)[key][0]
    return v.rstrip("/") if key.endswith("_url") else v


def repo() -> str:
    return get("repo")


def repo_url() -> str:
    return "https://github.com/" + get("repo")


def pages_url() -> str:
    return get("pages_url")


def site_url() -> str:
    return get("site_url")


def hf_repo() -> str:
    return get("hf_repo")


def hf_url() -> str:
    return "https://huggingface.co/datasets/" + get("hf_repo")


def site_skew(site: pathlib.Path) -> str | None:
    """None when site/config.js reads the database from this table's hf_repo; else what differs (the page is static, so an
    hf_repo override needs the same edit in site/config.js before a deploy)."""
    try:
        js = (site / "config.js").read_text()
    except OSError as e:
        return f"cannot read {site / 'config.js'}: {e}"
    want = f"/datasets/{hf_repo()}/"
    if want not in js:
        return f"site/config.js DB_URL does not read from {hf_repo()} (publish_config hf_repo): edit DB_URL to match"
    return None


def main(argv: list[str]) -> int:
    if len(argv) == 2 and argv[0] == "get" and argv[1] in DEFAULTS:
        print(get(argv[1]))
        return 0
    if argv in ([], ["show"]):
        for k, (v, src) in resolve().items():
            print(f"{k:10s} {v}  ({src})")
        return 0
    print(
        "usage: python3 -m principia.publish_config [show | get KEY]   keys: "
        + ", ".join(DEFAULTS),
        file=sys.stderr,
    )
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
