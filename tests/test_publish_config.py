"""principia/publish_config.py (one table of publishing identity) and the site/data version-skew guards (31 Dec review,
handover blockers 4 and 6). No network: every fetch is injected."""

from __future__ import annotations

import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

from principia import hf_upload, publish_config as PC, webindex

ROOT = Path(__file__).resolve().parents[1]
SITE = ROOT / "site"
KEY_CANARY = "sk-" + "do-not-print-0000"


def test_defaults_are_todays_addresses() -> None:
    assert PC.repo() == "makmanalp/principia-coordinator"
    assert PC.repo_url() == "https://github.com/makmanalp/principia-coordinator"
    assert PC.site_url() == "https://farmhand.akmanalp.com"
    assert PC.hf_repo() == "principia-math/collatz-knowledge-graph"
    assert (
        PC.hf_url()
        == "https://huggingface.co/datasets/principia-math/collatz-knowledge-graph"
    )
    assert (
        PC.pages_url() + "/llms.txt"
        == "https://makmanalp.github.io/principia-coordinator/llms.txt"
    )


def test_modules_read_the_table() -> None:
    from principia import farmhand_deploy, index_release, unified_export, update_check

    assert index_release.REPO == unified_export.REPO == update_check.REPO == PC.repo()
    assert (
        index_release.HF_REPO == PC.hf_repo()
        and farmhand_deploy.LIVE_URL == PC.site_url()
    )
    assert (
        webindex.REPO == PC.repo_url()
        and webindex.SCHEMA_DOC == PC.pages_url() + "/llms.txt"
    )


def test_toml_then_env_override_and_secrets_never_read(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    toml = tmp_path / "principia.toml"
    toml.write_text(
        f'[account]\nuser = "x"\n[lit]\napi_key = "{KEY_CANARY}"\n'
        '[publish]\nrepo = "org/mirror"\nsite_url = "https://kg.example.org/"\nunknown = "ignored"\n'
    )
    got = PC.resolve(toml)
    assert (
        got["repo"] == ("org/mirror", "principia.toml")
        and got["hf_repo"][1] == "default"
    )
    assert PC.get("site_url", toml) == "https://kg.example.org"  # no trailing slash
    assert KEY_CANARY not in json.dumps(got) and "unknown" not in got
    monkeypatch.setenv("PRINCIPIA_PUBLISH_REPO", "env/wins")
    assert PC.resolve(toml)["repo"] == ("env/wins", "env")
    with pytest.raises(KeyError):
        PC.get("token", toml)


def test_cli_get_and_show_for_shell_scripts(tmp_path: Path) -> None:
    toml = tmp_path / "principia.toml"
    toml.write_text(f'[lit]\napi_key = "{KEY_CANARY}"\n[publish]\nhf_repo = "org/data"\n')
    env = {
        "PATH": "/usr/bin:/bin",
        "PRINCIPIA_CONFIG": str(toml),
        "PRINCIPIA_PUBLISH_REPO": "a/b",
    }
    run = lambda *a: subprocess.run(  # noqa: E731
        [sys.executable, "-m", "principia.publish_config", *a],
        cwd=ROOT,
        env=env,
        capture_output=True,
        text=True,
    )
    assert run("get", "repo").stdout == "a/b\n"
    assert run("get", "hf_repo").stdout == "org/data\n"
    show = run("show")
    assert (
        "a/b  (env)" in show.stdout
        and "org/data  (principia.toml)" in show.stdout
        and KEY_CANARY not in show.stdout
    )
    assert run("get", "nope").returncode == 2


def test_publish_script_reads_the_repo_from_the_table() -> None:
    sh = (ROOT / "tools" / "publish_index.sh").read_text()
    assert "python3 -m principia.publish_config get repo" in sh
    assert not re.search(r'REPO="[\w-]+/[\w-]+"', sh)


def test_no_identity_literal_outside_the_table() -> None:
    """Moving the repo, site or dataset is a one-place edit. Allowed: the table, comments/docstrings naming the default,
    the litkit standalone client (no principia imports), the feed's fixed entry-id tag, and the static site config."""
    pat = re.compile(
        r"makmanalp/principia-coordinator|farmhand\.akmanalp|principia-math/collatz-knowledge-graph"
    )
    allowed = {"principia/publish_config.py", "principia/litkit/snapshot_db.py"}
    hits = []
    for p in [*(ROOT / "principia").rglob("*.py"), *(ROOT / "tools").glob("*.sh")]:
        rel = str(p.relative_to(ROOT))
        if rel in allowed:
            continue
        for i, line in enumerate(p.read_text().splitlines(), 1):
            code = line.split("#", 1)[0] if p.suffix == ".sh" else line
            if (
                pat.search(code)
                and not code.lstrip().startswith(('"""', "#"))
                and '"""' not in code
            ):
                hits.append(f"{rel}:{i}")
    assert hits == []


def test_site_config_reads_the_default_dataset_and_knows_the_schema() -> None:
    js = (SITE / "config.js").read_text()
    assert PC.site_skew(SITE) is None and f"/datasets/{PC.DEFAULTS['hf_repo']}/" in js
    assert hf_upload.site_max_schema(js) == int(
        webindex.WEB_SCHEMA
    )  # bump both together: site first


def test_site_skew_names_an_hf_repo_override(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    shutil.copy(SITE / "config.js", tmp_path / "config.js")
    monkeypatch.setenv("PRINCIPIA_PUBLISH_HF_REPO", "org/moved")
    why = PC.site_skew(tmp_path)
    assert why and "org/moved" in why and "DB_URL" in why
    assert "cannot read" in (PC.site_skew(tmp_path / "none") or "")


# ---------------------------------------------------------------------- site first, data second (hf_upload)
def test_site_max_schema_parses_and_falls_back_for_a_page_without_it() -> None:
    assert hf_upload.site_max_schema("export const MAX_WEB_SCHEMA = 9;") == 9
    assert (
        hf_upload.site_max_schema('export const DB_URL = "x";')
        == hf_upload.LEGACY_MAX_WEB_SCHEMA
    )


def test_site_check_refuses_old_or_unreadable_page_and_passes_a_current_one(
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    urls: list[str] = []

    def fetch_of(body: bytes | None):
        def fetch(url: str) -> bytes | None:
            urls.append(url)
            return body

        return fetch

    now = int(webindex.WEB_SCHEMA)
    assert (
        hf_upload.site_check(fetch_of(f"export const MAX_WEB_SCHEMA = {now};".encode()))
        is None
    )
    assert urls[-1] == PC.site_url() + "/config.js"
    old = hf_upload.site_check(
        fetch_of(f"export const MAX_WEB_SCHEMA = {now - 1};".encode())
    )
    assert old and "deploy the site first" in old
    assert "cannot read" in (hf_upload.site_check(fetch_of(None)) or "")
    monkeypatch.setattr(
        webindex, "WEB_SCHEMA", str(hf_upload.LEGACY_MAX_WEB_SCHEMA + 1)
    )
    assert hf_upload.site_check(
        fetch_of(b'export const DB_URL = "x";')
    )  # a page from before the constant: too old


def test_upload_refuses_before_staging_when_the_site_is_behind(tmp_path: Path) -> None:
    (tmp_path / hf_upload.MANIFEST).write_text(
        json.dumps({"version": "3.2026-12-31", "sha256": "a"})
    )
    calls: list[list[str]] = []

    def run(args: list[str]) -> subprocess.CompletedProcess[str]:
        calls.append(args)
        return subprocess.CompletedProcess(args, 0, "", "")

    built: list[Path] = []
    code, line = hf_upload.upload(
        tmp_path,
        None,
        repo="o/r",
        run=run,
        build=built.append,
        check_site=lambda: "the live page reads up to 4",
    )
    assert code == 1 and "refused" in line and "up to 4" in line
    assert built == [] and not [c for c in calls if c[0] == "upload"]


# ---------------------------------------------------------------------- the page (site/boot.js, app.js)
def test_app_shows_the_skew_message_instead_of_opening() -> None:
    src = (SITE / "app.js").read_text()
    assert (
        "MAX_WEB_SCHEMA" in src
        and "schemaSkew(b, MAX_WEB_SCHEMA)" in src
        and "e?.skew ? e.message" in src
    )


@pytest.mark.skipif(not shutil.which("node"), reason="node not installed")
def test_schema_skew_message_in_node(tmp_path: Path) -> None:
    (tmp_path / "boot.mjs").write_text((SITE / "boot.js").read_text())
    (tmp_path / "t.mjs").write_text(
        'import { schemaSkew } from "./boot.mjs";\n'
        "console.log(JSON.stringify([schemaSkew({web_schema: '5'}, 5), schemaSkew({web_schema: '4'}, 5),"
        " schemaSkew({}, 5), schemaSkew({web_schema: '6'}, 5)]));\n"
    )
    out = subprocess.run(
        ["node", str(tmp_path / "t.mjs")],
        capture_output=True,
        text=True,
        timeout=60,
        check=True,
    )
    same, older, none, newer = json.loads(out.stdout)
    assert same is None and older is None and none is None
    assert "older than the data" in newer and "Reload" in newer and "6" in newer


@pytest.mark.parametrize("skipped, rc", [(False, 0), (True, 1)])
def test_publish_script_hf_failure_fails_only_when_release_was_skipped(
    tmp_path: Path, skipped: bool, rc: int
) -> None:
    script = (ROOT / "tools" / "publish_index.sh").read_text()
    tail = script[script.index('(cd "$ROOT" && python3 -m principia.hf_upload') :]
    if skipped:
        (tmp_path / "github_release_skipped").write_text("x\n")
    head = (
        'set -euo pipefail; python3() { return 1; }; chores_status() { echo "partial: $1"; }\n'
        f'ROOT="{tmp_path}"; OUT="{tmp_path}"\n'
    )
    r = subprocess.run(["bash", "-c", head + tail], capture_output=True, text=True)
    assert r.returncode == rc
    assert ("nothing was published" in r.stdout) == skipped
