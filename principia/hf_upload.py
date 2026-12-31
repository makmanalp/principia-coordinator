"""hf_upload: push the dated snapshot to the Hugging Face dataset, tagged with its version (#400).

  python3 -m principia.hf_upload OUT [OLD_MANIFEST] [--dry-run]

OUT is the directory tools/publish_index.sh exported to (unified_public.jsonl.gz + manifest). Steps: pick the release version
(the new manifest's when the snapshot changed against OLD_MANIFEST, else the current release's), skip when the HF repo already
has a tag with that name, rebuild work/hf-staging from the snapshot (`--export-hf --from-snapshot`), `hf upload` it with the
version as the commit message, then tag that commit with the version, so HF revisions match `index-<date>`. Card, licences and
structure are written by unified_hf, not here. The token is never read: `hf` uses its own login. `--dry-run` prints the commands.

Deploy order (site first, data second): the upload refuses when the live Farmhand page (publish_config site_url, its
config.js MAX_WEB_SCHEMA) cannot read webindex.WEB_SCHEMA yet, or cannot be read. Run `./p farmhand deploy` first.
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path
from typing import Any

from principia import index_release, paths, publish_config

Run = Callable[[list[str]], "subprocess.CompletedProcess[str]"]
STAGING = paths.ROOT / "work" / "hf-staging"
MANIFEST = "unified_public.manifest.json"


def hf_bin() -> str | None:
    """The hf CLI: the checkout's .venv first (`uv sync` installs huggingface_hub, group "publish"), else PATH."""
    v = paths.ROOT / ".venv" / "bin" / "hf"
    return str(v) if v.exists() else shutil.which("hf")


LEGACY_MAX_WEB_SCHEMA = 5  # pages deployed before config.js carried MAX_WEB_SCHEMA (31 Dec) read up to layout 5
_MAX_RX = re.compile(r"export\s+const\s+MAX_WEB_SCHEMA\s*=\s*(\d+)")


def site_max_schema(config_js: str) -> int:
    """The newest web_schema a page's config.js says it reads (an older page without the constant: LEGACY_MAX_WEB_SCHEMA)."""
    m = _MAX_RX.search(config_js)
    return int(m.group(1)) if m else LEGACY_MAX_WEB_SCHEMA


def site_check(
    fetch: Callable[[str], bytes | None] | None = None, site: str | None = None
) -> str | None:
    """None when the live page reads this checkout's WEB_SCHEMA; else why the data must wait for a site deploy."""
    from principia import farmhand_deploy, webindex

    url = (site or publish_config.site_url()) + "/config.js"
    body = (fetch or farmhand_deploy.default_fetch)(url)
    if body is None:
        return f"cannot read {url} to check the page reads web schema {webindex.WEB_SCHEMA} (site first, data second)"
    have = site_max_schema(body.decode("utf-8", "replace"))
    if have < int(webindex.WEB_SCHEMA):
        return (
            f"the live page reads web schema up to {have}, this data is {webindex.WEB_SCHEMA}: "
            "deploy the site first (./p farmhand deploy), then rerun"
        )
    return None


PROXY_PLACEHOLDER = "hf_placeholder_injected_by_proxy"
_proxy: bool | None = None


def proxy_injects_token() -> bool:
    """True when a request with no token still authenticates: a cloud session whose egress proxy adds the user's HF
    key (31 Dec, Fugue's test). The hf CLI refuses to start without a local token, so it then gets a placeholder."""
    global _proxy
    if _proxy is None:
        from principia.litkit import net

        try:
            with net.urlopen("https://huggingface.co/api/whoami-v2", timeout=20) as r:
                _proxy = r.status == 200
        except Exception:
            _proxy = False
    return _proxy


def hf_env() -> dict[str, str] | None:
    """The environment for the hf CLI: unchanged (None) when a token is configured or nothing injects one."""
    if (
        os.environ.get("HF_TOKEN")
        or (Path.home() / ".cache" / "huggingface" / "token").exists()
    ):
        return None
    if not proxy_injects_token():
        return None
    return {**os.environ, "HF_TOKEN": PROXY_PLACEHOLDER}


def run_hf(args: list[str]) -> subprocess.CompletedProcess[str]:
    exe = hf_bin()
    if exe is None:
        return subprocess.CompletedProcess(
            ["hf", *args], 127, "", "hf CLI not found: run `uv sync` (group publish)"
        )
    return subprocess.run(
        [exe, *args], capture_output=True, text=True, timeout=1800, env=hf_env()
    )


def release_version(man: dict[str, Any], old: dict[str, Any] | None) -> str:
    """The version of the release the snapshot belongs to: a changed snapshot made a new one; an unchanged one is still the old."""
    if old and old.get("sha256") == man.get("sha256") and old.get("version"):
        return str(old["version"])
    return str(man["version"])


def tags(repo: str, run: Run = run_hf) -> set[str]:
    r = run(["repos", "tag", "list", repo, "--type", "dataset"])
    if r.returncode != 0:
        raise RuntimeError(f"hf tag list failed: {r.stderr.strip()[:200]}")
    return {w.strip(",;'\"[]") for w in r.stdout.split()}


def stage(out: Path, staging: Path = STAGING) -> dict[str, int]:
    from principia import unified_hf

    if (
        staging.name == "hf-staging" and staging.exists()
    ):  # generated folder: rebuilt from the snapshot every time
        shutil.rmtree(staging)
    counts = unified_hf.export_hf(staging, str(out / "unified_public.jsonl.gz"))
    # Farmhand (site/) reads this read-optimised SQLite over HTTP ranges from the dataset root (user OK, 24 Dec).
    from principia import webindex

    boot = webindex.build(out / "unified_public.jsonl.gz", staging, log=lambda _m: None)
    return {**counts, webindex.DB_NAME: int(boot["bytes"])}


def upload(
    out: Path,
    old: dict[str, Any] | None = None,
    repo: str = index_release.HF_REPO,
    run: Run = run_hf,
    dry: bool = False,
    staging: Path = STAGING,
    build: Callable[[Path], Any] | None = None,
    check_site: Callable[[], str | None] | None = None,
) -> tuple[int, str]:
    """Returns (exit code, one line). Skips when the version is already tagged on HF; never raises for an hf failure."""
    man = json.loads((out / MANIFEST).read_text())
    version = release_version(man, old)
    if dry:
        have: set[str] = set()
    else:
        try:
            have = tags(repo, run)
        except (RuntimeError, OSError, subprocess.SubprocessError) as e:
            return 1, f"hf upload skipped: {e}"
    if version in have:
        return 0, f"hf: {repo} already has {version}: nothing to upload"
    if dry:
        return (
            0,
            f"hf dry run: would stage {staging}, `hf upload {repo} {staging} . --type dataset --commit-message {version}`, tag {version}",
        )
    why = (
        check_site() if check_site else None
    )  # main() passes site_check: the page must read the new layout first
    if why:
        return 1, f"hf upload refused: {why}"
    try:
        (build or (lambda o: stage(o, staging)))(out)
    except (ValueError, OSError) as e:
        return 1, f"hf upload refused: {e}"
    up = run(
        [
            "upload",
            repo,
            str(staging),
            ".",
            "--type",
            "dataset",
            "--commit-message",
            version,
        ]
    )
    if up.returncode != 0:
        return 1, f"hf upload failed: {up.stderr.strip()[:200]}"
    tg = run(
        [
            "repos",
            "tag",
            "create",
            repo,
            version,
            "--type",
            "dataset",
            "-m",
            f"index snapshot {version}",
        ]
    )
    if tg.returncode != 0:
        return 1, f"hf uploaded {version} but tagging failed: {tg.stderr.strip()[:200]}"
    return 0, f"hf: uploaded {version} to {repo} and tagged it"


def main(argv: list[str]) -> int:
    dry = "--dry-run" in argv
    args = [a for a in argv if a != "--dry-run"]
    if not args:
        print(__doc__)
        return 2
    old_p = Path(args[1]) if len(args) > 1 and args[1] else None
    old = (
        json.loads(old_p.read_text())
        if old_p and old_p.is_file() and old_p.stat().st_size
        else None
    )
    code, line = upload(Path(args[0]), old, dry=dry, check_site=site_check)
    print(line)
    return code


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
