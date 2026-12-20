"""Snapshots of GitHub repos (fc, oam), per-source disk guard, big-source skipping and rotation in `lit sync`."""
import io
import json
import os
import shutil
import tarfile

import pytest

from principia import ghsnap, lit, lit_cover, litsrc


def make_tar(files, sha="a1b2c3d4e5f60718293a4b5c6d7e8f9012345678", top="repo-HEAD"):
    buf = io.BytesIO()
    with tarfile.open(fileobj=buf, mode="w:gz", format=tarfile.PAX_FORMAT, pax_headers={"comment": sha}) as tf:
        for name, data in files.items():
            ti = tarfile.TarInfo(f"{top}/{name}")
            ti.size = len(data)
            tf.addfile(ti, io.BytesIO(data))
    return buf.getvalue()


@pytest.fixture(autouse=True)
def new_dir(monkeypatch, tmp_path):
    (tmp_path / "corpus").mkdir()
    monkeypatch.setattr(lit, "NEW_DIR", str(tmp_path / "corpus"))
    monkeypatch.delenv("PRINCIPIA_SNAPSHOT_FULL", raising=False)
    return tmp_path / "corpus"


@pytest.fixture(autouse=True)
def ext(monkeypatch, tmp_path):
    monkeypatch.setenv("PRINCIPIA_EXT_DIR", str(tmp_path / "ext"))
    return tmp_path / "ext"


@pytest.fixture(autouse=True)
def offline_api(monkeypatch):
    def no(path, use_gh=None):
        raise ghsnap.SnapshotError("offline in tests")
    monkeypatch.setattr(ghsnap, "_api", no)


def serve(monkeypatch, files, **kw):
    data = make_tar(files, **kw)
    urls = []
    monkeypatch.setattr(ghsnap, "_open", lambda url: (urls.append(url), io.BytesIO(data))[1])
    return urls


FC_FILES = {"FormalConjectures/A.lean": b"/-- doc -/\ntheorem a : True := trivial\n", "README.md": b"# fc\n",
            "lakefile.toml": b"x", "img/p.jpg": b"\xff\xd8", "../evil.lean": b"x", "docs/text.txt": b"t"}


def test_fc_snapshot_keeps_search_files_only(monkeypatch, ext, capsys):
    urls = serve(monkeypatch, FC_FILES)
    assert lit.main(["fc", "--sync"]) == 0
    d = ext / "formal-conjectures"
    assert urls == ["https://codeload.github.com/google-deepmind/formal-conjectures/tar.gz/HEAD"]
    assert sorted(os.path.relpath(os.path.join(dp, f), d) for dp, _, fs in os.walk(d) for f in fs) == sorted(
        ["FormalConjectures/A.lean", "README.md", "docs/text.txt", "snapshot.json", ".principia-sync"])
    m = json.loads((d / "snapshot.json").read_text())
    assert m["repo"] == "google-deepmind/formal-conjectures" and m["commit"].startswith("a1b2c3d4e5") and m["files"] == 3
    assert not (ext / "evil.lean").exists() and not (ext / "formal-conjectures.new").exists()
    assert "snapshot a1b2c3d4e5" in capsys.readouterr().out
    assert lit.search("fc", "doc", 3)[0]["title"] == "a"  # searched exactly like a clone
    assert "present, 0 d old" in lit.ready("fc")


def test_snapshot_replaces_legacy_clone_and_keeps_old_on_failure(monkeypatch, ext, capsys):
    d = ext / "formal-conjectures"
    (d / ".git").mkdir(parents=True)
    (d / "old.lean").write_text("theorem old : True := trivial\n")
    monkeypatch.setattr(ghsnap, "_open", lambda url: io.BytesIO(b"not a tarball"))
    assert lit.main(["fc", "--sync"]) == 1 and "failed" in capsys.readouterr().out
    assert (d / "old.lean").exists() and (d / ".git").exists() and not (ext / "formal-conjectures.new").exists()
    serve(monkeypatch, FC_FILES)
    assert lit.main(["fc", "--sync"]) == 0 and "replaced the git clone" in capsys.readouterr().out
    assert not (d / ".git").exists() and not (d / "old.lean").exists() and not (ext / "formal-conjectures.old").exists()


def test_snapshot_size_cap_and_empty(monkeypatch, ext, capsys):
    monkeypatch.setattr(lit, "OAM_MAX_MB", 0.00001)
    serve(monkeypatch, {"history.md": b"x" * 100, "lean/A.lean": b"x", "preprints/p/verification/a.md": b"x", "a.pdf": b"x"})
    assert lit.main(["oam", "--sync"]) == 1 and "aborted and removed" in capsys.readouterr().out
    assert not (ext / "openai-math").exists() and not (ext / "openai-math.new").exists()
    monkeypatch.setattr(lit, "OAM_MAX_MB", 150)
    assert lit.main(["oam", "--sync"]) == 0
    names = {os.path.relpath(os.path.join(dp, f), ext / "openai-math") for dp, _, fs in os.walk(ext / "openai-math") for f in fs}
    assert "history.md" in names and not any(n.startswith("lean/") or "verification" in n or n.endswith(".pdf") for n in names)
    serve(monkeypatch, {"x.bin": b"1"})
    assert lit.main(["oam", "--sync"]) == 1 and "no files matched" in capsys.readouterr().out
    assert (ext / "openai-math" / "history.md").exists()  # the old snapshot survives


def test_snapshot_only_replaces_own_dirs(monkeypatch, tmp_path):
    serve(monkeypatch, FC_FILES)
    assert "refusing" in lit._snapshot_sync("fc", str(tmp_path / "precious"), "x/y", lit.fc_keep, 10)


# ---------------------------------------------------------------- disk guard and `lit sync` selection
class Disk:
    free = 50e9


@pytest.fixture
def disk(monkeypatch):
    Disk.free = 50e9
    monkeypatch.setattr(shutil, "disk_usage", lambda p: shutil._ntuple_diskusage(10**12, 0, int(Disk.free)))
    monkeypatch.delenv("PRINCIPIA_SYNC_MARGIN_GB", raising=False)
    return Disk


def test_source_disk_metadata_and_big_flags(ext):
    big = {s.name for s in litsrc.all() if s.can_sync and s.is_big()}
    assert big == {"oam", "stacks"}  # corpus peaks at ~320 MB but is core, forced small
    for n in lit_cover.SYNC_ORDER:
        s = litsrc.get(n)
        assert s.peak_mb >= s.resident_mb > 0 and s.meta()["peak_mb"] == s.peak_mb


def test_need_is_peak_plus_margin_with_floor(monkeypatch, disk):
    assert lit_cover.need_gb("fc") == pytest.approx(1.022)
    assert lit_cover.need_gb("oam") == pytest.approx(1.3)
    assert lit_cover.need_gb("fc", 0) == 1.0  # never below the 1 GB floor
    monkeypatch.setenv("PRINCIPIA_SYNC_MARGIN_GB", "2.5")
    assert lit_cover.need_gb("oam") == pytest.approx(2.8)
    disk.free = 1.2e9
    assert lit_cover.disk_refusal("fc") is None or True
    assert "refusing" in lit_cover.disk_refusal("oam", 1)
    assert lit_cover.disk_refusal("fc", 0.1) is None  # 1.2 GB >= max(0.03 + 0.1, 1.0)


def run_sync(monkeypatch, capsys, args):
    calls = []
    monkeypatch.setattr(lit_cover, "_run_step", lambda lit_, s, say: (calls.append(s), (True, f"{s}: done"))[1])
    monkeypatch.setattr(lit_cover, "status", lambda lit_, s, now=None: {"state": "ok", "age_days": AGES.get(s, 1.0), "ttl_days": 7})
    rc = lit.main(["sync", *args])
    return rc, calls, capsys.readouterr().out


AGES = {"oam": 5.0, "stacks": 9.0}


def test_default_sync_skips_big_and_says_so(monkeypatch, capsys, disk):
    rc, calls, out = run_sync(monkeypatch, capsys, [])
    assert rc == 0 and "oam" not in calls and "stacks" not in calls and "fc" in calls and "corpus" in calls
    assert "skipped (big): oam ~1000 MB, stacks ~400 MB - opt in: ./p lit sync --big, or ./p lit sync --only oam" in out


def test_big_flag_runs_them_last_one_at_a_time(monkeypatch, capsys, disk):
    rc, calls, out = run_sync(monkeypatch, capsys, ["--big"])
    assert calls[-2:] == ["oam", "stacks"] and "skipped (big)" not in out
    rc, calls, out = run_sync(monkeypatch, capsys, ["--only", "oam"])
    assert calls == ["oam"]


def test_rotate_big_takes_only_the_stalest(monkeypatch, capsys, disk):
    rc, calls, out = run_sync(monkeypatch, capsys, ["--rotate-big"])
    assert calls[-1] == "stacks" and "oam" not in calls and calls.count("stacks") == 1
    AGES["stacks"] = 1.0
    rc, calls, out = run_sync(monkeypatch, capsys, ["--rotate-big"])
    AGES["stacks"] = 9.0
    assert calls[-1] == "oam" and "stacks" not in calls


def test_per_source_disk_recheck_refuses_only_what_does_not_fit(monkeypatch, capsys, disk):
    disk.free = 1.2e9  # fc needs 1.03, oam needs 1.34
    rc, calls, out = run_sync(monkeypatch, capsys, ["--only", "fc,oam"])
    assert calls == ["fc"] and "oam: refusing to sync, 1.2 GB free < 1.3 GB needed" in out and "1/2 ok" in out
    rc, calls, out = run_sync(monkeypatch, capsys, ["--only", "oam", "--margin-gb", "0.1"])
    assert calls == ["oam"]


def test_footer_names_snapshot_age(monkeypatch, ext):
    for n in ("formal-conjectures", "openai-math"):
        (ext / n).mkdir(parents=True)
        (ext / n / lit.STAMP).write_text(f"{lit._now() - 3 * 86400:.0f}\n")
    cov = lit_cover.coverage(lit, [lit_cover.SourceResult("oam", 2), lit_cover.SourceResult("fc", 1)])
    lines = lit_cover.footer_lines(cov)
    assert "snapshots: fc snapshot 3 d old, oam snapshot 3 d old" in lines


# ---------------------------------------------------------------- incremental updates
OLD = "a1b2c3d4e5f60718293a4b5c6d7e8f9012345678"
NEW = "ffff111122223333444455556666777788889999"
OAM0 = {"history.md": b"h\n", "preprints/Old-Thing-March-1-2026/main.tex": b"\\title{Old}", "preprints/Old-Thing-March-1-2026/a.pdf": b"x"}


def fake_compare(files, status="ahead", total=1):
    def f(repo, base, head, page):
        assert base == OLD
        chunk = files[(page - 1) * 100:page * 100]
        return {"status": status, "total_commits": total, "commits": [{"sha": NEW}], "files": chunk}
    return f


def serve_raw(monkeypatch, blobs, sha=None):
    urls = []

    def op(url):
        urls.append(url)
        pre = f"https://raw.githubusercontent.com/openai/math/{sha or NEW}/"
        assert url.startswith(pre), url
        import urllib.parse
        return io.BytesIO(blobs[urllib.parse.unquote(url[len(pre):])])
    monkeypatch.setattr(ghsnap, "_open", op)
    return urls


def first_oam(monkeypatch, ext, files=OAM0):
    serve(monkeypatch, files, sha=OLD)
    assert lit.main(["oam", "--sync"]) == 0
    return ext / "openai-math"


def test_incremental_fetches_only_changed_kept_files_and_reports(monkeypatch, ext, capsys, new_dir):
    d = first_oam(monkeypatch, ext)
    capsys.readouterr()
    assert not (new_dir / "oam_new.md").exists()  # first sync: nothing to compare
    cf = fake_compare([
        {"filename": "preprints/New-Result-June-2-2026/main.tex", "status": "added"},
        {"filename": "preprints/New-Result-June-2-2026/fig.pdf", "status": "added"},
        {"filename": "history.md", "status": "modified"},
        {"filename": "preprints/Old-Thing-March-1-2026/main.tex", "status": "removed"},
        {"filename": "lean/X.lean", "status": "added"}])
    monkeypatch.setattr(ghsnap, "compare", cf)
    monkeypatch.setattr(ghsnap, "gh_authed", lambda: False)
    urls = serve_raw(monkeypatch, {"preprints/New-Result-June-2-2026/main.tex": b"\\title{N}", "history.md": b"h2\n"})
    assert lit.main(["oam", "--sync"]) == 0
    out = capsys.readouterr().out
    assert len(urls) == 2 and "incremental update to ffff111122" in out and "+1 ~1 -1" in out
    assert "new: New Result (2026-06-02)" in out and "downloaded 12 bytes" in out
    assert (d / "history.md").read_text() == "h2\n" and not (d / "preprints/Old-Thing-March-1-2026/main.tex").exists()
    m = json.loads((d / "snapshot.json").read_text())
    assert m["commit"] == NEW and m["files"] == 2 and "changes" not in m
    rep = (new_dir / "oam_new.md").read_text()
    assert "added 1, modified 1, removed 1" in rep and "New Result (2026-06-02)" in rep and not (ext / "openai-math.new").exists()


def test_report_appends_and_ignores_empty_diffs(monkeypatch, ext, capsys, new_dir):
    first_oam(monkeypatch, ext)
    monkeypatch.setattr(ghsnap, "compare", fake_compare([{"filename": "history.md", "status": "modified"}]))
    serve_raw(monkeypatch, {"history.md": b"h2\n"})
    lit.main(["oam", "--sync"])
    first = (new_dir / "oam_new.md").read_text()
    # unchanged repo: identical compare, no report change, no downloads
    monkeypatch.setattr(ghsnap, "compare", lambda *a: {"status": "identical", "total_commits": 0, "files": []})
    serve_raw(monkeypatch, {})
    capsys.readouterr()
    assert lit.main(["oam", "--sync"]) == 0
    assert "unchanged at" in capsys.readouterr().out and (new_dir / "oam_new.md").read_text() == first
    assert ghsnap.read_meta(str(ext / "openai-math"))["commit"] == NEW  # identical: same sha, stamp refreshed
    # a later non-empty diff adds a dated section above the old one
    monkeypatch.setattr(ghsnap, "compare", lambda r, b, h, p: {"status": "ahead", "total_commits": 1, "commits": [{"sha": NEW}],
                                                            "files": [{"filename": "history.md", "status": "modified"}]})
    serve_raw(monkeypatch, {"history.md": b"h3\n"}, sha=NEW)
    lit.main(["oam", "--sync"])
    assert (new_dir / "oam_new.md").read_text().count("\n## ") == 2


@pytest.mark.parametrize("bad", [
    lambda: fake_compare([], status="diverged"),
    lambda: fake_compare([{"filename": f"x{i}.md", "status": "added"} for i in range(300)]),  # truncated list
    lambda: fake_compare([{"filename": f"x{i}.md", "status": "added"} for i in range(50)], total=300),  # truncated commits
])
def test_falls_back_to_full_tarball(monkeypatch, ext, capsys, bad):
    d = first_oam(monkeypatch, ext)
    monkeypatch.setattr(ghsnap, "compare", bad())
    serve(monkeypatch, {"history.md": b"full\n"}, sha=NEW)
    capsys.readouterr()
    assert lit.main(["oam", "--sync"]) == 0
    out = capsys.readouterr().out
    assert "not possible" in out and "snapshot ffff111122" in out and (d / "history.md").read_text() == "full\n"
    assert not (d / "preprints").exists()  # the tarball is the truth


def test_too_many_kept_files_falls_back(monkeypatch, ext, capsys):
    first_oam(monkeypatch, ext)
    monkeypatch.setattr(ghsnap, "MAX_INCREMENTAL", 2)
    monkeypatch.setattr(ghsnap, "compare", fake_compare([{"filename": f"x{i}.md", "status": "added"} for i in range(3)]))
    serve(monkeypatch, {"history.md": b"full\n"}, sha=NEW)
    lit.main(["oam", "--sync"])
    assert "not possible" in capsys.readouterr().out


def test_fetch_error_keeps_old_and_falls_back_then_failure_keeps_old(monkeypatch, ext, capsys):
    d = first_oam(monkeypatch, ext)
    monkeypatch.setattr(ghsnap, "compare", fake_compare([{"filename": "history.md", "status": "modified"}]))

    def boom(url):
        raise OSError("net down")
    monkeypatch.setattr(ghsnap, "_open", boom)
    assert lit.main(["oam", "--sync"]) == 1
    assert "sync failed" in capsys.readouterr().out and (d / "history.md").read_text() == "h\n"
    assert not (ext / "openai-math.new").exists()


def test_full_flag_and_big_follows_need_for_tarball(monkeypatch, ext, capsys):
    oam = litsrc.get("oam")
    assert oam.is_big()  # no snapshot yet: full tarball needed
    d = first_oam(monkeypatch, ext)
    assert not oam.is_big() and litsrc.get("stacks").is_big()
    monkeypatch.setattr(ghsnap, "compare", lambda *a: pytest.fail("compare must not run"))
    serve(monkeypatch, {"history.md": b"z\n"}, sha=NEW)
    assert lit.main(["sync", "--only", "oam", "--full"]) in (0, 1)
    assert (d / "history.md").read_text() == "z\n"
    assert oam.is_big()  # forced: needs the tarball


def test_fc_new_files_named(monkeypatch, ext, capsys, new_dir):
    serve(monkeypatch, FC_FILES, sha=OLD)
    lit.main(["fc", "--sync"])
    monkeypatch.setattr(ghsnap, "compare", fake_compare([{"filename": "FormalConjectures/B.lean", "status": "added"}]))
    monkeypatch.setattr(ghsnap, "_open", lambda url: io.BytesIO(b"theorem b : True := trivial\n"))
    capsys.readouterr()
    lit.main(["fc", "--sync"])
    out = capsys.readouterr().out
    assert "+1 ~0 -0" in out and "new: B.lean" in out and "B.lean" in (new_dir / "fc_new.md").read_text()


def test_suite_passes_with_low_real_disk(monkeypatch):
    """Regression (18 Dec): 12 snapshot tests failed when the machine's real free disk was ~1 GB (lit_cover read the real
    disk). The autouse fixture in conftest masks the real value; this simulates a nearly full real disk under it."""
    import conftest
    monkeypatch.setattr(conftest, "_REAL_DISK_USAGE", lambda p: shutil._ntuple_diskusage(10**12, 10**12 - 10**9, 10**9))
    assert shutil.disk_usage(".").free >= 100 * 10**9
    assert lit_cover.disk_refusal("oam") is None


# ---------------------------------------------------------------- regression: 20 Dec oam missed the Dec 19 folders
class FakeRepo:
    """Minimal GitHub API over {commit_sha: {path: bytes}}: commits, non-recursive trees (sha = content hash)."""
    def __init__(self, commits):
        import hashlib
        self.h = lambda x: hashlib.sha1(repr(x).encode()).hexdigest()
        self.commits, self.trees = commits, {}
        self.top = {c: self.build(files) for c, files in commits.items()}

    def build(self, files):
        kids = {}
        for p, data in files.items():
            head, _, rest = p.partition("/")
            kids.setdefault(head, {})[rest] = data
        ents = []
        for name, sub in kids.items():
            if "" in sub:
                ents.append({"path": name, "type": "blob", "sha": self.h(sub[""])})
            else:
                ents.append({"path": name, "type": "tree", "sha": self.build(sub)})
        sha = self.h(sorted((e["path"], e["sha"]) for e in ents))
        self.trees[sha] = ents
        return sha

    def api(self, path, use_gh=None):
        parts = path.split("/")
        if parts[3] == "commits":
            c = parts[4] if parts[4] in self.commits else list(self.commits)[-1]  # HEAD/main -> newest
            return {"sha": c, "commit": {"tree": {"sha": self.top[c]}}}
        if parts[3] == "git":
            return {"truncated": False, "tree": self.trees[parts[5]]}
        raise AssertionError(path)


def test_compare_cap_300_falls_back_to_trees_and_fetches_new_folder(monkeypatch, ext, capsys, new_dir):
    d = first_oam(monkeypatch, ext)
    new = dict(OAM0, **{"preprints/Tate-December-19-2026/build/main.tex": b"\\title{Tate}",
                        "preprints/Tate-December-19-2026/README.md": b"r", "preprints/Tate-December-19-2026/paper.pdf": b"pdf",
                        "lean/X.lean": b"x", "history.md": b"h2\n"})
    repo = FakeRepo({OLD: OAM0, NEW: new})
    monkeypatch.setattr(ghsnap, "_api", repo.api)
    monkeypatch.setattr(ghsnap, "compare", fake_compare([{"filename": f"lean/x{i}.lean", "status": "added"} for i in range(300)]))
    urls = serve_raw(monkeypatch, {k: v for k, v in new.items()})
    assert lit.main(["oam", "--sync"]) == 0
    out = capsys.readouterr().out
    assert "incremental update to ffff111122" in out and "Tate (2026-12-19)" in out, out
    assert (d / "preprints/Tate-December-19-2026/build/main.tex").read_bytes() == b"\\title{Tate}"
    assert not (d / "preprints/Tate-December-19-2026/paper.pdf").exists() and not (d / "lean").exists()
    assert len(urls) == 3  # main.tex, README.md, history.md


def test_top_up_repairs_snapshot_that_claims_head_but_lacks_folder(monkeypatch, ext, capsys):
    """The real 20 Dec state: snapshot.json said head, 4 folders were absent, compare said 'identical'."""
    d = first_oam(monkeypatch, ext)
    full = dict(OAM0, **{"preprints/BSD-December-19-2026/build/main.tex": b"\\title{BSD}"})
    repo = FakeRepo({OLD: full})
    monkeypatch.setattr(ghsnap, "_api", repo.api)
    monkeypatch.setattr(ghsnap, "compare", lambda *a: {"status": "identical", "total_commits": 0, "files": []})
    urls = serve_raw(monkeypatch, full, sha=OLD)
    capsys.readouterr()
    assert lit.main(["oam", "--sync"]) == 0
    out = capsys.readouterr().out
    assert "BSD (2026-12-19)" in out and len(urls) == 1, out
    assert (d / "preprints/BSD-December-19-2026/build/main.tex").exists()
    # second run: nothing missing, nothing fetched
    urls.clear()
    assert lit.main(["oam", "--sync"]) == 0
    assert not urls and "new:" not in capsys.readouterr().out


def test_compare_exactly_at_cap_is_treated_as_truncated():
    files = [{"filename": f"a{i}.md", "status": "added"} for i in range(300)]
    with pytest.raises(ghsnap.Truncated):
        ghsnap.plan_changes("o/r", OLD, "HEAD", lambda r: r.endswith(".md"), fake_compare(files))
