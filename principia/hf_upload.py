"""hf_upload: push the dated snapshot to the Hugging Face dataset, tagged with its version (#400).

  python3 -m principia.hf_upload OUT [OLD_MANIFEST] [--dry-run]

OUT is the directory tools/publish_index.sh exported to (unified_public.jsonl.gz + manifest). Steps: pick the release version
(the new manifest's when the snapshot changed against OLD_MANIFEST, else the current release's), skip when the HF repo already
has a tag with that name, rebuild work/hf-staging from the snapshot (`--export-hf --from-snapshot`), `hf upload` it with the
version as the commit message, then tag that commit with the version, so HF revisions match `index-<date>`. Card, licences and
structure are written by unified_hf, not here. The token is never read: `hf` uses its own login. `--dry-run` prints the commands.
"""

from __future__ import annotations

import json
import shutil
import subprocess
import sys
from collections.abc import Callable
from pathlib import Path
from typing import Any

from principia import index_release, paths

Run = Callable[[list[str]], "subprocess.CompletedProcess[str]"]
STAGING = paths.ROOT / "work" / "hf-staging"
MANIFEST = "unified_public.manifest.json"


def run_hf(args: list[str]) -> subprocess.CompletedProcess[str]:
    return subprocess.run(["hf", *args], capture_output=True, text=True, timeout=1800)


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
    code, line = upload(Path(args[0]), old, dry=dry)
    print(line)
    return code


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
