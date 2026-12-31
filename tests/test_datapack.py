"""`./p data pack|unpack` and the chores doctor (backlog #606): round trip, refusals, secrets never packed."""

from __future__ import annotations

import argparse
import io
import json
import subprocess
import sys
import tarfile
from pathlib import Path

import pytest

from principia import chores, datadoctor, datapack, guard, paths, pub

PLANTED = "sk-test-0123456789abcdef"


def fake_root(tmp: Path) -> Path:
    r = tmp / "data"
    for i in range(3):
        d = r / "work/library" / f"paper{i}"
        d.mkdir(parents=True)
        (d / "text.txt").write_text(f"paper {i} text\n")
    nc = r / "log/notes_cache"
    nc.mkdir(parents=True)
    for i in range(20):
        (nc / f"n-{i:04d}.md").write_text(f"note {i}\n")
    lc = r / "log/lit_cache/ghdocs"
    lc.mkdir(parents=True)
    for i in range(5):
        (lc / f"doc{i}.txt").write_text("doc\n")
    (r / "work/corpus").mkdir(parents=True)
    (r / "work/corpus/INDEX.jsonl").write_text(
        "".join(json.dumps({"k": i}) + "\n" for i in range(10))
    )
    (r / "work/corpus/fts.sqlite").write_bytes(b"derived, never packed")
    (r / "principia.toml").write_text('[account]\nuser = "someone"\nproject = "p"\n')
    return r


@pytest.fixture
def env(tmp_path: Path, monkeypatch: pytest.MonkeyPatch) -> Path:
    monkeypatch.setattr(datadoctor, "releases_refused", lambda: False)  # no gh probe in tests
    sec = tmp_path / "secrets.env"
    sec.write_text(f"export SOME_API_KEY={PLANTED}\nSHORT=abc\n")
    monkeypatch.setenv("PRINCIPIA_SECRETS_ENV", str(sec))
    monkeypatch.setattr(guard, "free_gb", lambda p: 50.0)
    return fake_root(tmp_path)


def _checkout(tmp: Path) -> Path:
    c = tmp / "checkout"  # not a git repo: nothing counts as tracked
    c.mkdir(exist_ok=True)
    return c


def test_every_registry_entry_is_classified() -> None:
    assert set(paths.REGISTRY) == set(datapack.PACK) | set(datapack.DERIVED)
    assert not set(datapack.PACK) & set(datapack.DERIVED)


def test_round_trip(env: Path, tmp_path: Path) -> None:
    pk, m = datapack.pack(env, tmp_path / "out", checkout=_checkout(tmp_path))
    assert pk.exists() and (pk.parent / (pk.name + ".manifest.json")).exists()
    assert (
        m["entries"]["notes_cache"]["files"] == 20
        and m["entries"]["notes_cache"]["records"] == 20
    )
    assert m["entries"]["library"]["records"] == 3
    assert m["entries"]["index"]["records"] == 10
    assert m["config"]["included"] and m["config"]["keys"] == [
        "account.project",
        "account.user",
    ]
    assert (env / datapack.BASELINE_REL).exists()
    with tarfile.open(pk, "r:*") as tf:
        names = tf.getnames()
    assert names[0] == datapack.MANIFEST_NAME
    assert "work/corpus/fts.sqlite" not in names  # derived
    assert not any(n.split("/")[-1].startswith("._") for n in names)
    new = tmp_path / "new"
    m2, lines = datapack.unpack(pk, new)
    assert "manifest verified" in lines[0]
    for rel in (
        "log/notes_cache/n-0007.md",
        "work/library/paper2/text.txt",
        "log/lit_cache/ghdocs/doc4.txt",
        "principia.toml",
    ):
        assert (new / rel).read_bytes() == (env / rel).read_bytes()
    assert not (new / "work/corpus/fts.sqlite").exists()
    assert not list(new.glob(".data-unpack-*"))
    # a second unpack over identical files is a no-op, not a conflict
    datapack.unpack(pk, new)


def test_unpack_refuses_tampered_pack(env: Path, tmp_path: Path) -> None:
    pk, _m = datapack.pack(env, tmp_path / "out", checkout=_checkout(tmp_path))
    bad = tmp_path / "bad.tar.gz"
    with tarfile.open(pk, "r:*") as src, tarfile.open(bad, "w:gz") as dst:
        for ti in src.getmembers():
            f = src.extractfile(ti)
            data = f.read() if f else b""
            if ti.name == "log/notes_cache/n-0003.md":
                data = b"changed\n"
                ti.size = len(data)
            dst.addfile(ti, io.BytesIO(data))
    new = tmp_path / "new"
    with pytest.raises(datapack.PackError, match="n-0003.md: size/sha256 differ"):
        datapack.unpack(bad, new)
    assert not (new / "log/notes_cache").exists()  # nothing moved
    assert not list(new.glob(".data-unpack-*"))


def test_unpack_refuses_a_missing_member(env: Path, tmp_path: Path) -> None:
    pk, _m = datapack.pack(env, tmp_path / "out", checkout=_checkout(tmp_path))
    bad = tmp_path / "short.tar.gz"
    with tarfile.open(pk, "r:*") as src, tarfile.open(bad, "w:gz") as dst:
        for ti in src.getmembers():
            if ti.name != "work/library/paper1/text.txt":
                dst.addfile(ti, src.extractfile(ti))
    with pytest.raises(
        datapack.PackError, match="paper1/text.txt: in the manifest but missing"
    ):
        datapack.unpack(bad, tmp_path / "new")


def test_unpack_refuses_to_overwrite_other_content(env: Path, tmp_path: Path) -> None:
    pk, _m = datapack.pack(env, tmp_path / "out", checkout=_checkout(tmp_path))
    new = tmp_path / "new"
    (new / "log/notes_cache").mkdir(parents=True)
    (new / "log/notes_cache/n-0001.md").write_text("newer local copy\n")
    with pytest.raises(datapack.PackError, match="exist with other content"):
        datapack.unpack(pk, new)
    assert (new / "log/notes_cache/n-0001.md").read_text() == "newer local copy\n"
    datapack.unpack(pk, new, force=True)
    assert (new / "log/notes_cache/n-0001.md").read_text() == "note 1\n"


def test_secrets_never_packed(env: Path, tmp_path: Path) -> None:
    (env / "log/lit_cache/secrets.env").write_text(f"X={PLANTED}\n")
    (env / "log/lit_cache/.env").write_text("Y=1\n")
    (env / "log/lit_cache/gh_token.txt").write_text("t\n")
    pk, m = datapack.pack(env, tmp_path / "out", checkout=_checkout(tmp_path))
    with tarfile.open(pk, "r:*") as tf:
        names = tf.getnames()
        blob = b"".join(
            (tf.extractfile(t) or io.BytesIO()).read()
            for t in tf.getmembers()
            if t.isfile()
        )
    assert not any(n.endswith(("secrets.env", ".env", "gh_token.txt")) for n in names)
    assert PLANTED.encode() not in blob
    assert sorted(m["entries"]["lit_cache"]["excluded"]) == [
        "log/lit_cache/.env",
        "log/lit_cache/gh_token.txt",
        "log/lit_cache/secrets.env",
    ]


def test_secret_value_in_data_refuses_and_names_only_the_key(
    env: Path, tmp_path: Path
) -> None:
    (env / "log/notes_cache/n-0005.md").write_text(f"oops {PLANTED}\n")
    with pytest.raises(datapack.PackError) as ei:
        datapack.pack(env, tmp_path / "out", checkout=_checkout(tmp_path))
    assert "n-0005.md contains the value of SOME_API_KEY" in str(ei.value)
    assert PLANTED not in str(ei.value)
    assert not list((tmp_path / "out").glob("*.tar.*"))


def test_config_with_credential_keys_is_left_out(env: Path, tmp_path: Path) -> None:
    (env / "principia.toml").write_text(
        '[account]\nuser = "u"\napi_token = "zzzzzzzzzzzz"\n'
    )
    pk, m = datapack.pack(env, tmp_path / "out", checkout=_checkout(tmp_path))
    assert not m["config"]["included"] and "account.api_token" in m["config"]["why"]
    assert "zzzz" not in json.dumps(m)
    with tarfile.open(pk, "r:*") as tf:
        assert "principia.toml" not in tf.getnames()
    _m, lines = datapack.unpack(pk, tmp_path / "new")
    assert any("principia.toml" in ln and "create it" in ln for ln in lines)


# ---------------------------------------------------------------- doctor
ALL_TOOLS = dict.fromkeys(datadoctor.FIX, True)


def test_doctor_ok_then_refuses_a_shrunken_input(env: Path, tmp_path: Path) -> None:
    datapack.pack(
        env, tmp_path / "out", checkout=_checkout(tmp_path)
    )  # writes the baseline manifest
    cdir = tmp_path / "chores"
    probs, _info, _ = datadoctor.check(env, cdir, ["notes", "index"], tools=ALL_TOOLS)
    assert probs == []
    for i in range(5):  # 20 -> 15 notes: 25% smaller
        (env / f"log/notes_cache/n-{i:04d}.md").unlink()
    probs, _info, _ = datadoctor.check(env, cdir, ["notes"], tools=ALL_TOOLS)
    assert any(
        p.startswith(
            "notes_cache: expected >= 19 records (last good manifest had 20), found 15"
        )
        for p in probs
    )
    probs, info, _ = datadoctor.check(
        env,
        cdir,
        ["notes"],
        allow_small={"notes_cache": "pruned on purpose"},
        tools=ALL_TOOLS,
    )
    assert probs == [] and any(
        "allowed small" in i and "pruned on purpose" in i for i in info
    )


def test_doctor_last_successful_cycle_is_a_baseline(env: Path, tmp_path: Path) -> None:
    cdir = tmp_path / "chores"
    datadoctor.record_good(cdir, env)
    (env / "work/corpus/INDEX.jsonl").write_text('{"k": 1}\n')
    probs, _info, _ = datadoctor.check(env, cdir, [], tools=ALL_TOOLS)
    assert probs == [
        "index: expected >= 9 records (last successful cycle had 10), found 1"
    ]


def test_doctor_missing_required_input_and_logins(env: Path, tmp_path: Path) -> None:
    import shutil

    shutil.rmtree(env / "log/lit_cache")
    probs, info, _ = datadoctor.check(
        env,
        tmp_path / "c",
        ["publish", "site"],
        tools={**ALL_TOOLS, "hf": False, "node": False},
    )
    assert any(p.startswith("lit_cache: required input missing") for p in probs)
    assert any(
        p.startswith("publish: needs hf (login), not present; fix: ") for p in probs
    )
    assert any(
        p.startswith("site: needs node (on PATH), not present; fix: ") for p in probs
    )
    assert any("hf MISSING" in i for i in info)
    # a planned run without publish/site does not need the logins
    probs, _i, _ = datadoctor.check(
        env, tmp_path / "c", ["notes"], tools={**ALL_TOOLS, "hf": False}
    )
    assert not any("needs" in p for p in probs)


def test_doctor_unknown_allow_small_entry(env: Path, tmp_path: Path) -> None:
    probs, _i, _ = datadoctor.check(
        env, tmp_path / "c", [], allow_small={"nope": "x"}, tools=ALL_TOOLS
    )
    assert probs and probs[0].startswith("--allow-small: unknown entry nope")


def test_chores_runs_doctor_as_step_zero(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("PRINCIPIA_CHORES_DIR", str(tmp_path / "chores"))
    monkeypatch.setattr(guard, "free_gb", lambda p: 50.0)
    marker = tmp_path / "ran.txt"
    steps = {
        n: chores.Step(
            n,
            n,
            lambda ctx, n=n: [
                [sys.executable, "-c", f"open({str(marker)!r},'a').write({n!r}+'\\n')"]
            ],
        )
        for n in chores.STEP_NAMES
    }
    out: list[str] = []
    calls: list[list[str]] = []
    good: list[bool] = []

    def refuse(
        opts: argparse.Namespace, planned: list[str], say: object
    ) -> tuple[int, None]:
        calls.append(planned)
        return 1, None

    root = tmp_path / "root"
    root.mkdir()
    opts = chores.build_parser().parse_args(["--only", "notes"])
    opts.argv = []
    res = chores.run_chores(opts, steps=steps, root=root, say=out.append, doctor=refuse)
    assert res.code == 1 and calls == [["notes"]] and not marker.exists()

    def ok(
        opts: argparse.Namespace, planned: list[str], say: object
    ) -> tuple[int, object]:
        return 0, lambda: good.append(True)

    opts = chores.build_parser().parse_args(["--only", "notes"])
    opts.argv = []
    res = chores.run_chores(opts, steps=steps, root=root, say=out.append, doctor=ok)
    assert res.code == 0 and marker.read_text() == "notes\n" and good == [True]


def test_chores_allow_small_parses() -> None:
    o = chores.build_parser().parse_args(
        [
            "--doctor",
            "--allow-small",
            "library",
            "moved PDFs",
            "--allow-small",
            "seen",
            "reset",
        ]
    )
    assert o.doctor and datadoctor.allow_map(o) == {
        "library": "moved PDFs",
        "seen": "reset",
    }


# ---------------------------------------------------------------- export checkout
def test_export_dir_source(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch, capsys: pytest.CaptureFixture[str]
) -> None:
    assert pub.export_dir_source(str(tmp_path)) == (tmp_path, "--dir")
    monkeypatch.setenv("PRINCIPIA_EXPORT_DIR", str(tmp_path / "x"))
    assert pub.export_dir_source() == (tmp_path / "x", "PRINCIPIA_EXPORT_DIR")
    assert pub.export_dir() == tmp_path / "x"
    pub.say_export_source()
    assert "(PRINCIPIA_EXPORT_DIR)" in capsys.readouterr().err


# ---------------------------------------------------------------- split packs, fetch
def _big_root(env: Path) -> Path:
    import os

    (env / "work/library/big").mkdir(parents=True)
    (env / "work/library/big/paper.pdf").write_bytes(
        os.urandom(int(2.5 * (1 << 20)))
    )  # incompressible: 3 parts of 1M
    return env


def test_split_round_trip_from_the_parts_directory(env: Path, tmp_path: Path) -> None:
    out = tmp_path / "out"
    idx, _m = datapack.pack(
        _big_root(env),
        out,
        checkout=_checkout(tmp_path),
        split=datapack.parse_size("1M"),
    )
    doc = json.loads(idx.read_text())
    assert idx.name.endswith(".parts.json") and len(doc["parts"]) == 3
    assert all(p["bytes"] <= 1 << 20 for p in doc["parts"])
    assert not list(out.glob("*.tar.zst")) and not list(
        out.glob("*.tar.gz")
    )  # only parts remain
    new = tmp_path / "new"
    datapack.unpack(out, new)
    assert (new / "work/library/big/paper.pdf").read_bytes() == (
        env / "work/library/big/paper.pdf"
    ).read_bytes()
    assert not list(new.glob(".data-*"))


def test_split_refuses_missing_or_bad_part(env: Path, tmp_path: Path) -> None:
    out = tmp_path / "out"
    idx, _m = datapack.pack(
        _big_root(env), out, checkout=_checkout(tmp_path), split=1 << 20
    )
    parts = json.loads(idx.read_text())["parts"]
    p1 = out / parts[1]["name"]
    data = bytearray(p1.read_bytes())
    data[100] ^= 0xFF
    p1.write_bytes(bytes(data))
    with pytest.raises(datapack.PackError, match=r"part001: size/sha256 differ"):
        datapack.unpack(out, tmp_path / "new")
    p1.unlink()
    with pytest.raises(datapack.PackError, match=r"part001: missing"):
        datapack.unpack(idx, tmp_path / "new")
    assert not (tmp_path / "new/work").exists()


def test_split_an_existing_pack_and_parse_size(env: Path, tmp_path: Path) -> None:
    pk, _m = datapack.pack(
        _big_root(env), tmp_path / "out", checkout=_checkout(tmp_path)
    )
    idx = datapack.split_pack(pk, 1 << 20, keep=True)
    assert pk.exists() and datapack.pack_bytes(idx) == pk.stat().st_size
    assert datapack.parse_size("95M") == 95 << 20 and datapack.parse_size(
        "1.5G"
    ) == int(1.5 * (1 << 30))
    with pytest.raises(datapack.PackError):
        datapack.parse_size("12")


def test_fetch_from_a_directory_then_unpack(env: Path, tmp_path: Path) -> None:
    idx, _m = datapack.pack(
        _big_root(env), tmp_path / "out", checkout=_checkout(tmp_path), split=1 << 20
    )
    got = datapack.fetch(str(tmp_path / "out"), tmp_path / "dl")
    assert {g.name for g in got} >= {idx.name} and len(
        got
    ) == 3 + 2  # parts, .parts.json, .manifest.json
    datapack.unpack(tmp_path / "dl", tmp_path / "new")
    assert (tmp_path / "new/log/notes_cache/n-0000.md").exists()


def test_fetch_rejects_a_bad_gh_release_spec(tmp_path: Path) -> None:
    with pytest.raises(datapack.PackError, match="OWNER/REPO@TAG"):
        datapack.fetch("gh-release:no-tag-here", tmp_path)


def test_unpack_zst_without_python_zstd_uses_the_tool(
    env: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    import shutil

    if not datapack.zstd_ok() or not shutil.which("zstd"):
        pytest.skip("needs Python zstd to write and the zstd tool to read")
    pk, _m = datapack.pack(env, tmp_path / "out", checkout=_checkout(tmp_path))
    assert pk.name.endswith(".zst")
    monkeypatch.setattr(datapack, "zstd_ok", lambda: False)  # as on Python < 3.14
    datapack.unpack(pk, tmp_path / "new")
    assert (tmp_path / "new/principia.toml").exists()


def test_lock_file_in_a_raw_counted_cache_does_not_refuse_unpack(
    env: Path, tmp_path: Path
) -> None:
    # the first real unpack refused "lit_cache: expected 2172 records, found 2171": the registry counts raw directory
    # entries, and gh_budget.json.lock is counted on disk but never packed
    (env / "log/lit_cache/gh_budget.json.lock").write_text("")
    (env / "log/lit_cache/gh_budget.json").write_text("{}")
    pk, m = datapack.pack(env, tmp_path / "out", checkout=_checkout(tmp_path))
    assert (
        m["entries"]["lit_cache"]["records"] == 3
    )  # ghdocs/, gh_budget.json, its lock
    datapack.unpack(pk, tmp_path / "new")
    assert not (tmp_path / "new/log/lit_cache/gh_budget.json.lock").exists()


def test_doctor_cloud_box_tools(env: Path, tmp_path: Path) -> None:
    # a fresh Linux clone (31 Dec): no rsync, no hf, gh unauthenticated, no export checkout
    have = {
        **ALL_TOOLS,
        "rsync": False,
        "hf": False,
        "gh": False,
        "export": False,
        "python3": False,
    }
    probs, info, _ = datadoctor.check(
        env, tmp_path / "c", ["publish", "site"], tools=have
    )
    joined = "\n".join(probs)
    for t in ("rsync", "hf", "gh", "export"):
        assert f"needs {t} " in joined
    assert any(p.startswith("every run: needs python3 (on PATH)") for p in probs)
    assert any("rsync missing; fix: " in i and "site step" in i for i in info)
    assert set(datadoctor.FIX) >= {t for ts in datadoctor.NEEDS.values() for t in ts}
    # nothing planned (an empty run) needs nothing
    assert not datadoctor.check(env, tmp_path / "c", [], tools=have)[0]


def test_doctor_refuses_publish_on_a_first_build(env: Path, tmp_path: Path) -> None:
    # fresh server (Profiterole431's open item): no unified index -> a failing source has no prior rows to keep
    probs, _i, _ = datadoctor.check(
        env, tmp_path / "c", ["index", "publish"], tools=ALL_TOOLS
    )
    assert any(p.startswith("unified_db: no prior index rows") for p in probs)
    assert not datadoctor.check(env, tmp_path / "c", ["index"], tools=ALL_TOOLS)[0]
    probs, info, _ = datadoctor.check(
        env,
        tmp_path / "c",
        ["publish"],
        allow_small={"unified_db": "first build, checked"},
        tools=ALL_TOOLS,
    )
    assert not probs and any("first build, checked" in i for i in info)
    import sqlite3

    db = sqlite3.connect(env / "work/corpus/unified.sqlite")
    db.execute("CREATE TABLE records (id TEXT)")
    db.execute("INSERT INTO records VALUES ('a')")
    db.commit()
    db.close()
    assert not datadoctor.check(env, tmp_path / "c", ["publish"], tools=ALL_TOOLS)[0]


def test_doctor_refusal_prints_a_chores_status_line(
    env: Path,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    pytest.importorskip("principia.chores_status")  # arrives with main's merge 0e076cb8
    monkeypatch.setenv("PRINCIPIA_CHORES_STEP", "doctor")
    monkeypatch.setenv("PRINCIPIA_DATA_ROOT", str(env))
    monkeypatch.setenv("PRINCIPIA_CHORES_DIR", str(tmp_path / "c"))
    monkeypatch.setattr(datadoctor, "tool_checks", lambda: ALL_TOOLS)
    import shutil

    shutil.rmtree(env / "log/notes_cache")
    opts = chores.build_parser().parse_args(["--only", "notes"])
    code, after = datadoctor.step0(opts, ["notes"], lambda s: None)
    assert code == 1 and after is None
    err = capsys.readouterr().err
    assert (
        'CHORES-STATUS {"status": "failed"' in err
        and "notes_cache: required input missing" in err
    )


def test_chores_doctor_refusal_writes_alert(
    env: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setenv("PRINCIPIA_DATA_ROOT", str(env))
    monkeypatch.setenv("PRINCIPIA_CHORES_DIR", str(tmp_path / "c"))
    monkeypatch.setattr(datadoctor, "tool_checks", lambda: ALL_TOOLS)
    if not hasattr(chores, "raise_alert"):
        pytest.skip("chores.raise_alert arrives with main's merge 0e076cb8")
    (env / "principia.toml").unlink()
    assert chores.main(["--doctor"]) == 1
    alert = (tmp_path / "c/ALERT").read_text()
    assert "--doctor refused" in alert and "config: required input missing" in alert
    (env / "principia.toml").write_text('[account]\nuser = "u"\n')
    (env / "work/corpus/unified.sqlite").unlink(missing_ok=True)
    chores.main(["--doctor", "--allow-small", "unified_db", "first build"])
    assert (
        tmp_path / "c/ALERT"
    ).exists()  # a clean doctor never clears a night's ALERT


def test_hf_cli_comes_from_the_venv_first(
    tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    from principia import hf_upload

    (tmp_path / ".venv/bin").mkdir(parents=True)
    monkeypatch.setattr(hf_upload.paths, "ROOT", tmp_path)
    monkeypatch.setattr(hf_upload.shutil, "which", lambda n: None)
    assert hf_upload.hf_bin() is None
    r = hf_upload.run_hf(["auth", "whoami"])
    assert r.returncode == 127 and "uv sync" in r.stderr
    (tmp_path / ".venv/bin/hf").write_text("")
    assert hf_upload.hf_bin() == str(tmp_path / ".venv/bin/hf")


# ---------------------------------------------------------------- pack --base (laptop handover, 31 Dec)
def _repo(d: Path, files: dict[str, str]) -> Path:
    for rel, text in files.items():
        (d / rel).parent.mkdir(parents=True, exist_ok=True)
        (d / rel).write_text(text)
    for args in (
        ["init", "-q"],
        ["add", "-A", "-f"],
        [
            "-c",
            "user.name=t",
            "-c",
            "user.email=t@t",
            "commit",
            "-qm",
            "x",
            "--no-verify",
        ],
    ):
        subprocess.run(
            ["git", "-c", "core.hooksPath=/dev/null", *args], cwd=d, check=True
        )
    return d


def _names(pk: Path) -> set[str]:
    with tarfile.open(pk, "r:*") as tf:
        return set(tf.getnames())


def test_pack_base_public_packs_what_the_export_lacks(
    env: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    same, missing = "work/library/paper0/text.txt", "work/library/paper1/text.txt"
    rewritten, stray = "work/library/paper2/text.txt", "work/library/paper3/text.txt"
    memory = "work/private/claude-memory/memory/MEMORY.md"
    for rel, text in ((memory, "memory\n"), (stray, "paper 3\n")):
        (env / rel).parent.mkdir(parents=True)
        (env / rel).write_text(text)
    private = {
        rel: (env / rel).read_text()
        for rel in (same, missing, rewritten, stray, memory)
    }
    _repo(env, private)  # the private checkout is the data root, as on the laptop
    export = _repo(
        tmp_path / "export", {same: private[same], rewritten: "<repo> rewritten\n"}
    )
    (export / stray).parent.mkdir(parents=True)
    (export / stray).write_text(private[stray])  # never committed: no clone brings it
    monkeypatch.setattr(paths, "ROOT", env)
    monkeypatch.setenv("PRINCIPIA_EXPORT_DIR", str(export))

    def run(out: str, *extra: str) -> Path:
        argv = ["pack", "--out", str(tmp_path / out), "--root", str(env), *extra]
        assert datapack.main(argv) == 0
        return next((tmp_path / out).glob("*.tar.[zg]*[tz]"))

    pub_pack = run("pub")  # default: public
    got = _names(pub_pack)
    assert {missing, rewritten, stray, memory} <= got and same not in got
    got = _names(run("priv", "--base", "private"))
    assert not {same, missing, rewritten, stray, memory} & got

    # onto a clone of the export: the public copy of a rewritten file is replaced without --force
    clone = tmp_path / "clone"
    subprocess.run(["git", "clone", "-q", str(export), str(clone)], check=True)
    _m, lines = datapack.unpack(pub_pack, clone)
    assert "1 public copies replaced" in lines[0]
    for rel in private:
        assert (clone / rel).read_text() == private[rel]
    # any other local content is still a conflict
    (clone / rewritten).write_text("local edit\n")
    with pytest.raises(datapack.PackError, match="exist with other content"):
        datapack.unpack(pub_pack, clone)


def test_pack_base_public_refuses_without_an_export(
    env: Path,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    monkeypatch.setenv("PRINCIPIA_EXPORT_DIR", str(tmp_path / "nowhere"))
    out = tmp_path / "out"
    assert datapack.main(["pack", "--out", str(out), "--root", str(env)]) == 1
    assert "set PRINCIPIA_EXPORT_DIR" in capsys.readouterr().err
    assert not list(out.glob("*")) if out.exists() else True
    monkeypatch.setattr(pub, "export_dir_source", lambda arg=None: (None, "none found"))
    with pytest.raises(datapack.PackError, match="no public export checkout"):
        datapack.resolve_base("public")
    assert datapack.resolve_base("private") is None


def test_zstd_ok_false_when_compression_package_missing(monkeypatch) -> None:  # 31 Dec cloud rehearsal: Python 3.13
    import importlib.util

    from principia import datapack

    def boom(name: str) -> None:
        raise ModuleNotFoundError("No module named 'compression'")

    monkeypatch.setattr(importlib.util, "find_spec", boom)
    assert datapack.zstd_ok() is False


def test_pack_retries_when_a_file_changes_mid_pack(monkeypatch, tmp_path) -> None:  # 31 Dec: live logs changed
    from principia import datapack

    calls: list[int] = []

    def once(*a, **k):
        calls.append(1)
        if len(calls) == 1:
            raise datapack.PackChanged("refused: 1 file(s) changed while packing")
        return tmp_path / "p.tar.gz", {}

    monkeypatch.setattr(datapack, "_pack_once", once)
    assert datapack.pack(tmp_path, tmp_path)[0].name == "p.tar.gz"
    assert len(calls) == 2


def test_fetch_gh_release_uses_rest_and_retries_short_asset(monkeypatch, tmp_path) -> None:  # cloud: no GraphQL
    import json as _json
    import subprocess as _sp

    from principia import datapack

    seen: list[list[str]] = []
    tries = {"n": 0}

    def run(args, **k):
        seen.append(args)
        if args[:2] == ["gh", "api"] and "releases/tags/" in args[-1]:
            body = {"assets": [{"name": "principia-data-x.tar.gz.part000", "id": 7, "size": 4}]}
            return _sp.CompletedProcess(args, 0, _json.dumps(body), "")
        tries["n"] += 1
        k["stdout"].write(b"abcd" if tries["n"] > 1 else b"ab")  # first try cut off
        return _sp.CompletedProcess(args, 0, None, b"")

    monkeypatch.setattr(datapack.subprocess, "run", run)
    got = datapack.fetch("gh-release:o/r@data-1", tmp_path)
    assert [p.name for p in got] == ["principia-data-x.tar.gz.part000"]
    assert (tmp_path / "principia-data-x.tar.gz.part000").read_bytes() == b"abcd"
    assert all(a[:3] != ["gh", "release", "download"] for a in seen)


def test_doctor_notes_refused_release_writes_without_refusing(
    env: Path, tmp_path: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    monkeypatch.setattr(datadoctor, "releases_refused", lambda: True)
    probs, info, _ = datadoctor.check(env, tmp_path / "c", ["publish"], tools=ALL_TOOLS)
    assert datadoctor.HF_ONLY_NOTE in info and not any("release" in p for p in probs)
    _p, info, _ = datadoctor.check(env, tmp_path / "c", ["notes"], tools=ALL_TOOLS)
    assert datadoctor.HF_ONLY_NOTE not in info


def test_pack_carries_stacks_cards() -> None:  # 31 Dec: a cloud index built from the pack had no Stacks text
    from principia import datapack

    assert any(rel == "work/corpus/stacks_cards.jsonl" for rel, _ in datapack.EXTRA.values())
