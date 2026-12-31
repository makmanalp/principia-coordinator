"""tools/pubcheck.sh (shared scan), the export pre-commit hook, ./p pub refusals, tools/sparse.sh. No network, no push."""
import os
import pathlib
import shutil
import subprocess

import pytest

from principia import index_release, paths, pub

T = paths.TOOLS
MAIL = "someone@" + "akmanalp." + "com"   # built here so this file never trips the scan itself
pytestmark = pytest.mark.skipif(not shutil.which("git"), reason="needs git")


def check(d, env=None):
    e = {**os.environ, "PRINCIPIA_SECRETS_FILE": "/nonexistent", **(env or {})}
    return subprocess.run(["bash", str(T / "pubcheck.sh"), str(d)], capture_output=True, text=True, env=e)


def git(d, *a):
    return subprocess.run(["git", "-C", str(d), "-c", "user.name=Pub Bot", "-c", "user.email=bot@example.org", *a],
                          capture_output=True, text=True)


def export_repo(tmp_path):
    d = tmp_path / "export"
    d.mkdir()
    git(d, "init", "-q")
    (d / "README.md").write_text("hello\n")
    git(d, "add", "-A"); git(d, "commit", "-q", "-m", "init")
    return d


def test_clean_tree_passes(tmp_path):
    (tmp_path / "a.md").write_text("fine, and the secrets file is mentioned\n")
    assert check(tmp_path).returncode == 0


def test_planted_forbidden_files_fail(tmp_path):
    for rel in ("log/active.md", "work/x/paper.pdf", "work/library/k/text.txt", "work/library/k/text.clean.md", "work/library/k/text.ocr.txt", "work/corpus/a.sqlite3", "work/data/x.bin"):
        d = tmp_path / rel.replace("/", "_"); (d / pathlib.Path(rel).parent).mkdir(parents=True)
        (d / rel).write_text("x")
        r = check(d)
        assert r.returncode == 4 and rel in r.stdout, (rel, r.stdout)


def test_planted_email_fails_and_token_words_skip_lit_paths(tmp_path):
    OA, SE = "oa" + "uth", "sec" + "ret"  # built at runtime so this file passes the export check itself
    (tmp_path / "n.md").write_text("contact " + MAIL + "\n")
    r = check(tmp_path)
    assert r.returncode == 2 and "n.md:1" in r.stdout
    ok = tmp_path / "ok"; (ok / "work/library/k").mkdir(parents=True)
    (ok / "work/library/k/s.md").write_text(f"an {OA} paper, a {SE} sauce\n")
    (ok / "work/lit").mkdir(parents=True)  # works ledger holds paper titles, e.g. a quantum key-distillation preprint
    (ok / "work/lit/works.tsv").write_text(f"work:x\toam:Entanglement-with-zero-distillable-{SE}-key\n")
    assert check(ok).returncode == 0
    (ok / "x.md").write_text(f"the {OA} token\n")
    assert check(ok).returncode == 2


def test_secrets_value_fails(tmp_path):
    sec = tmp_path / "secrets.env"; sec.write_text("export S2_API_KEY=abcdef0123456789xyz\n")
    d = tmp_path / "t"; d.mkdir(); (d / "f.md").write_text("key abcdef0123456789xyz\n")
    assert check(d, {"PRINCIPIA_SECRETS_FILE": str(sec)}).returncode == 3


def test_hook_blocks_staged_hit_however_it_got_there(tmp_path):
    d = export_repo(tmp_path)
    assert subprocess.run(["bash", str(T / "install_export_hooks.sh"), str(d)], capture_output=True).returncode == 0
    hook = d / ".git/hooks/pre-commit"
    assert hook.exists() and (d / ".git/hooks/pubcheck.sh").exists()
    env = dict(os.environ, PRINCIPIA_SECRETS_FILE="/nonexistent")
    (d / "ok.md").write_text("fine\n"); git(d, "add", "ok.md")
    assert git(d, "commit", "-m", "ok").returncode == 0
    (d / "bad.md").write_text(MAIL + "\n")
    (d / "log").mkdir(); (d / "log/x.md").write_text("x")
    subprocess.run(["git", "-C", str(d), "add", "-f", "bad.md", "log/x.md"], env=env)   # forced add: no pubsync involved
    r = subprocess.run(["git", "-C", str(d), "-c", "user.name=a", "-c", "user.email=a@b.c", "commit", "-m", "bad"],
                       capture_output=True, text=True, env=env)
    assert r.returncode != 0 and "commit blocked" in r.stderr
    assert git(d, "log", "--format=%s").stdout.split() == ["ok", "init"]


@pytest.mark.skipif(not shutil.which("rsync") or not shutil.which("perl"), reason="needs rsync and perl")
def test_pub_refuses_on_privacy_hit_and_commits_nothing(tmp_path):
    src = tmp_path / "src"; (src / "tools").mkdir(parents=True)
    for f in ("pubsync.sh", "pubcheck.sh", "export.gitignore"):
        shutil.copy(T / f, src / "tools" / f)
    (src / "docs").mkdir(); (src / "README.md").write_text("contact " + MAIL + "\n")
    for f in ("AGENTS.md", "CLAUDE.md", "COORDINATOR.md", "BACKLOG.md", "WORKER.md", "NOTES.md", "LINES.md", "LICENSE", "LICENSE-docs", "principia.py", "pyproject.toml", "principia.example.toml"):
        (src / f).write_text("x\n")
    for dd in ("principia", "tests", "work"):
        (src / dd).mkdir()
    dst = export_repo(tmp_path)
    before = git(dst, "rev-parse", "HEAD").stdout
    ok, line = pub.run("msg", dst, sync=src / "tools" / "pubsync.sh", push=False)
    assert not ok and "refused" in line and "total" in line
    assert "README.md:1" in line  # the refusal names the line that tripped the check (user 19 Dec)
    assert git(dst, "rev-parse", "HEAD").stdout == before


def test_pub_step_times_lists_slow_steps():
    out = pub.step_times("noise\npubsync-times: rsync=3.1s cleanup=0.2s rewrite=0.4s check=9.0s\n", [("push", 1.5)])
    assert out == " [rsync 3.1s, check 9.0s, push 1.5s; total 14.2s]"
    assert pub.step_times("", [("commit", 0.3)]) == " [total 0.3s]"


def test_pub_refuses_without_checkout_or_identity(tmp_path, monkeypatch):
    monkeypatch.setenv("GIT_CONFIG_GLOBAL", "/dev/null"); monkeypatch.setenv("GIT_CONFIG_NOSYSTEM", "1")
    ok, line = pub.run("m", tmp_path / "nope")
    assert not ok and "refused" in line
    bare = tmp_path / "e"; bare.mkdir(); subprocess.run(["git", "-C", str(bare), "init", "-q"])
    assert pub.identity(bare) is None
    ok, line = pub.run("m", bare)
    assert not ok and "identity" in line


def test_pub_identity_from_last_commit(tmp_path):
    d = export_repo(tmp_path)    # commit author came from -c flags only, no repo config
    assert pub.identity(d) is not None


def test_sparse_profiles(tmp_path):
    r = tmp_path / "r"; r.mkdir(); git(r, "init", "-q")
    for rel in ("principia/a.py", "work/kg/k.md", "work/library/l.md", "work/other/o.md", "README.md", "p"):
        (r / rel).parent.mkdir(parents=True, exist_ok=True); (r / rel).write_text("x")
    git(r, "add", "-A"); git(r, "commit", "-q", "-m", "i")
    run = lambda *a: subprocess.run(["bash", str(T / "sparse.sh"), *a], cwd=r, capture_output=True, text=True)
    assert run("code").returncode == 0
    assert (r / "work/kg/k.md").exists() and (r / "principia/a.py").exists()
    assert not (r / "work/other/o.md").exists() and not (r / "work/library/l.md").exists()
    assert run("research").returncode == 0 and (r / "work/other/o.md").exists()
    assert run("off").returncode == 0 and (r / "work/library/l.md").exists()
    assert run("bogus").returncode == 2


def test_word_inside_a_longer_word_is_not_a_hit(tmp_path):
    # 19 Dec: "coauthor" tripped the credential-word check and refused a publish
    OA = "oa" + "uth"
    (tmp_path / "a.md").write_text(f"the citation/co{OA}or graph, co{OA}orship counts\n")
    assert check(tmp_path).returncode == 0
    (tmp_path / "b.md").write_text(f"an {OA.upper()} flow\n")
    assert check(tmp_path).returncode == 2


def test_sandbox_secret_word_in_lean_exact_files_is_not_a_hit(tmp_path):
    # 22 Dec: the lean exact sandbox tests and probe name a dummy credential-like file; that refused two pushes
    d = export_repo(tmp_path)
    (d / "tests").mkdir()
    (d / "principia").mkdir()
    word = "sec" + "ret"
    (d / "tests" / "test_lean_exact.py").write_text(f"{word} = tmp_path / 'x.lean'\n")
    (d / "principia" / "leanexact.py").write_text(f"def probe({word}: str) -> None: ...\n")
    assert check(d).returncode == 0
    (d / "principia" / "other.py").write_text(f"{word} = 1\n")
    assert check(d).returncode == 2


def test_secrets_hit_names_file_and_line_but_not_the_value(tmp_path):
    value = "abcdef0123456789xyz"
    sec = tmp_path / "secrets.env"; sec.write_text(f"export S2_API_KEY={value}\n")
    d = tmp_path / "t"; (d / "sub").mkdir(parents=True); (d / "sub/f.md").write_text(f"ok\nkey {value}\n")
    r = check(d, {"PRINCIPIA_SECRETS_FILE": str(sec)})
    assert r.returncode == 3 and value not in r.stdout + r.stderr
    assert pub.location(r.stdout) == "sub/f.md:2"


DUMP = "[n-0123456789] channel=findings--p1 time=2026-12-23 06:51 UTC author=@someone via Codex · GPT-6\n## Title\n\nbody\n"
ANCHOR = '## Title\n\n<a id="n-0123456789"></a>*2026-12-23 06:51 UTC · @someone via Codex · GPT-6*\n\nbody\n'
ORDINARY = (
    "# Note on [n-0123456789]\n\nBuilds on n-0123456789 (via Claude Code). [n-abcdef0123] is cited here too.\n"
    '<a id="n-0123456789"></a> our own anchor\n'
)


@pytest.mark.skipif(not shutil.which("rsync") or not shutil.which("perl"), reason="needs rsync and perl")
def test_pubsync_drops_note_copies_and_keeps_our_notes(tmp_path):
    # 22 Dec: other people's note bodies were pushed as work/p350-alfred-r25/n24.txt and .../note_efa.txt
    src = tmp_path / "src"
    (src / "tools").mkdir(parents=True)
    for f in ("pubsync.sh", "pubcheck.sh", "export.gitignore"):
        shutil.copy(T / f, src / "tools" / f)
    for f in ("AGENTS.md", "CLAUDE.md", "COORDINATOR.md", "BACKLOG.md", "WORKER.md", "NOTES.md", "LINES.md",
              "README.md", "LICENSE", "LICENSE-docs", "principia.py", "pyproject.toml", "principia.example.toml"):
        (src / f).write_text("x\n")
    for dd in ("docs", "principia", "tests", "work"):
        (src / dd).mkdir()
    private = {"work/x/notes/a.txt": "body\n", "work/x/n-0123456789.txt": "body\n", "work/x/n24.txt": DUMP,
               "work/x/note_efa.txt": DUMP, "work/x/src/n-0123456789.md": DUMP, "work/x/saved.md": ANCHOR}
    dst = export_repo(tmp_path)
    for rel, text in {**private, "work/x/NOTE.md": ORDINARY}.items():
        for root in (src, dst):  # dst too: a copy exported before the rule existed must be removed
            (root / rel).parent.mkdir(parents=True, exist_ok=True)
            (root / rel).write_text(text)
    env = {**os.environ, "PRINCIPIA_SECRETS_FILE": "/nonexistent"}
    r = subprocess.run(["bash", str(src / "tools" / "pubsync.sh"), str(dst)], capture_output=True, text=True, env=env)
    assert r.returncode == 0, r.stdout + r.stderr
    assert [rel for rel in private if (dst / rel).exists()] == []
    assert (dst / "work/x/NOTE.md").read_text() == ORDINARY
    assert (src / "work/x/n24.txt").exists()  # only the export is pruned
    # #565: clones keep a principia.toml; the export's .gitignore is managed and covers it
    ignored = (dst / ".gitignore").read_text().splitlines()
    assert {"principia.toml", "secrets*.env", "__pycache__/", "*.pyc", ".claims/", "log/"} <= set(ignored)
    (dst / "principia.toml").write_text("x\n")
    assert git(dst, "check-ignore", "-q", "principia.toml").returncode == 0


def test_scan_flags_note_dump_headers_under_work(tmp_path):
    (tmp_path / "work/x").mkdir(parents=True)
    for name, text in (("n24.txt", DUMP), ("saved.md", ANCHOR), ("bin.txt", DUMP + "\0")):
        (tmp_path / "work/x" / name).write_text(text)
        r = check(tmp_path)
        assert r.returncode == 2 and f"work/x/{name}:" in r.stdout, (name, r.stdout)
        (tmp_path / "work/x" / name).unlink()


def test_scan_passes_citations_and_late_quotes(tmp_path):
    (tmp_path / "work/x").mkdir(parents=True)
    (tmp_path / "work/x/NOTE.md").write_text(ORDINARY)
    (tmp_path / "work/x/MEMO.md").write_text("intro\n" * 20 + DUMP)  # a quote far down is not a note copy
    (tmp_path / "docs").mkdir()
    (tmp_path / "docs/CLI.md").write_text(DUMP)  # only work/ holds saved note bodies
    r = check(tmp_path)
    assert r.returncode == 0, r.stdout


def test_farmhand_host_passes_but_email_domain_still_fails(tmp_path):
    """User, 24 Dec: the public site host farmhand.<domain> may be linked; the bare domain (the email's) is still refused."""
    dom = "akmanalp." + "com"
    (tmp_path / "README.md").write_text(f"Search at <https://farmhand.{dom}/>\n")
    assert check(tmp_path).returncode == 0
    (tmp_path / "c.md").write_text(f"see https://{dom}/ or write to someone@{dom}\n")
    r = check(tmp_path)
    assert r.returncode == 2 and "c.md:1" in r.stdout


def stub_pub(tmp_path: pathlib.Path, monkeypatch: pytest.MonkeyPatch, moves: int, rc: int = 0, touched: str = "principia") -> tuple[pathlib.Path, pathlib.Path, pathlib.Path]:
    """A source repo, an export repo and a sync script that commits to the source on its first `moves` runs."""
    src = tmp_path / "src"
    src.mkdir()
    git(src, "init", "-q")
    git(src, "commit", "-q", "--allow-empty", "-m", "i")
    runs = tmp_path / "runs"
    sync = tmp_path / "sync.sh"
    sync.write_text(
        f'echo run >> "{runs}"\n'
        f'if [ "$(wc -l < "{runs}")" -le {moves} ]; then n="$(wc -l < "{runs}")"; mkdir -p "{src}/{touched}"; '
        f'echo "$n" > "{src}/{touched}/f"; git -C "{src}" add -A; '
        f'git -C "{src}" -c user.name=a -c user.email=a@b.c commit -q -m moved; fi\n'
        f'echo new > "$1/new.md"\nexit {rc}\n'
    )
    start, unchanged = index_release.check_start, index_release.check_unchanged
    monkeypatch.setattr(index_release, "check_start", lambda: start(src))
    monkeypatch.setattr(index_release, "check_unchanged", lambda h: unchanged(h, src))
    monkeypatch.setattr(pub, "RETRY_S", 0.0)
    return export_repo(tmp_path), sync, runs


@pytest.mark.parametrize("moves,ok,n", [(0, True, 1), (1, True, 2), (2, False, 2)])
def test_pub_retries_once_when_the_source_head_moves(tmp_path, monkeypatch, moves, ok, n):
    # 24 Dec: pub refused "git HEAD moved during the run" whenever another agent committed during the sync
    dst, sync, runs = stub_pub(tmp_path, monkeypatch, moves)
    source = index_release.check_start()[0]
    got, line = pub.run("msg", dst, sync=sync, push=False, source=source)
    assert got is ok and len(runs.read_text().split()) == n, line
    if ok:
        head = git(tmp_path / "src", "rev-parse", "HEAD").stdout.strip()
        assert git(dst, "log", "-1", "--format=%b").stdout.strip() == f"from {head}"
    else:
        assert line.startswith("pub: refused: git HEAD moved during the run (") and line.endswith("); nothing was committed")


def test_pub_does_not_retry_when_only_logs_were_committed(tmp_path, monkeypatch):
    # #568: a `./p finish` commit (log/, NOTES.md) during the sync is not a moved source
    dst, sync, runs = stub_pub(tmp_path, monkeypatch, 2, touched="log")
    got, line = pub.run("msg", dst, sync=sync, push=False, source=index_release.check_start()[0])
    assert got and len(runs.read_text().split()) == 1, line


def test_pub_never_retries_a_privacy_hit(tmp_path, monkeypatch):
    dst, sync, runs = stub_pub(tmp_path, monkeypatch, moves=2, rc=2)
    ok, line = pub.run("msg", dst, sync=sync, push=False, source=index_release.check_start()[0])
    assert not ok and "pubsync exit 2" in line and len(runs.read_text().split()) == 1


def test_pub_refreshes_a_stale_installed_hook_from_the_source(tmp_path):
    # 24 Dec: the export's own copy of pubcheck.sh stayed old after tools/pubcheck.sh changed and refused pub
    dst = export_repo(tmp_path)
    assert subprocess.run(["bash", str(T / "install_export_hooks.sh"), str(dst)], capture_output=True).returncode == 0
    hooks = dst / ".git/hooks"
    (hooks / "pubcheck.sh").write_text("#!/bin/bash\necho stale; exit 2\n")
    (hooks / "pre-commit").write_text("#!/bin/bash\n# pre-commit-export (old)\nexit 1\n")
    src = tmp_path / "src"
    shutil.copytree(T / "hooks", src / "tools" / "hooks")
    shutil.copy(T / "pubcheck.sh", src / "tools")
    sync = src / "tools" / "pubsync.sh"
    sync.write_text('echo new > "$1/new.md"\n')
    ok, line = pub.run("msg", dst, sync=sync, push=False)
    assert ok, line
    assert (hooks / "pubcheck.sh").read_bytes() == (src / "tools/pubcheck.sh").read_bytes()
    assert (hooks / "pre-commit").read_bytes() == (T / "hooks/pre-commit-export").read_bytes()
    before = (hooks / "pubcheck.sh").stat().st_ino
    pub.refresh_hook(dst, sync.parent)
    assert (hooks / "pubcheck.sh").stat().st_ino == before  # unchanged content is not rewritten


def test_pub_installs_no_hook_where_none_was(tmp_path):
    dst = export_repo(tmp_path)
    pub.refresh_hook(dst, T)
    assert not (dst / ".git/hooks/pubcheck.sh").exists() and not (dst / ".git/hooks/pre-commit").exists()


@pytest.mark.skipif(not shutil.which("rsync") or not shutil.which("perl"), reason="needs rsync and perl")
def test_work_private_never_reaches_the_export_whatever_its_name(tmp_path):
    """31 Dec review: work/ is default-open, so new private material goes under work/private/. The intent, not a mirror of
    pattern lists: files there with ordinary names (NOTE.md, README.md, a nested folder) never reach the export, a copy
    already exported is removed, and pubcheck refuses the path if it ever got in another way."""
    src = tmp_path / "src"
    (src / "tools").mkdir(parents=True)
    for f in ("pubsync.sh", "pubcheck.sh", "export.gitignore"):
        shutil.copy(T / f, src / "tools" / f)
    for f in ("AGENTS.md", "CLAUDE.md", "COORDINATOR.md", "BACKLOG.md", "WORKER.md", "NOTES.md", "LINES.md",
              "README.md", "LICENSE", "LICENSE-docs", "principia.py", "pyproject.toml", "principia.example.toml"):
        (src / f).write_text("x\n")
    for dd in ("docs", "principia", "tests", "work"):
        (src / dd).mkdir()
    planted = ("work/private/NOTE.md", "work/private/README.md", "work/private/plan/deep/notes.md")
    dst = export_repo(tmp_path)
    for rel in planted:
        for root in (src, dst):
            (root / rel).parent.mkdir(parents=True, exist_ok=True)
            (root / rel).write_text("# a plan\n\nordinary words\n")
    (src / "work/public-map/NOTE.md").parent.mkdir(parents=True)
    (src / "work/public-map/NOTE.md").write_text("# map\n")
    env = {**os.environ, "PRINCIPIA_SECRETS_FILE": "/nonexistent"}
    r = subprocess.run(["bash", str(src / "tools" / "pubsync.sh"), str(dst)], capture_output=True, text=True, env=env)
    assert r.returncode == 0, r.stdout + r.stderr
    assert not (dst / "work/private").exists()
    assert (dst / "work/public-map/NOTE.md").exists()  # the rest of work/ still syncs
    # the clone ignores what is kept private: every work/ exclude of pubsync is in the export's .gitignore, by construction
    # (fresh-clone test 31 Dec: work/corpus/fringe.jsonl was excluded but not ignored, so test_fringe failed there)
    import re
    excluded = set(re.findall(r"--exclude '(work/[^']*)'", (T / "pubsync.sh").read_text()))
    ignored = set((dst / ".gitignore").read_text().splitlines())
    assert {"work/private", "work/corpus/fringe.jsonl", "work/corpus/fringe_pool.jsonl"} <= excluded
    assert excluded <= ignored
    (dst / "work/private/later.md").parent.mkdir(parents=True)
    (dst / "work/private/later.md").write_text("x\n")
    assert git(dst, "check-ignore", "-q", "work/private/later.md").returncode == 0
    shutil.rmtree(dst / "work/private")
    # pubcheck: the path is forbidden even when it arrives some other way (a hand copy, a forced add)
    (dst / "work/private").mkdir()
    (dst / "work/private/x.md").write_text("fine words\n")
    c = check(dst)
    assert c.returncode == 4 and "work/private/x.md" in c.stdout


@pytest.mark.skipif(not shutil.which("rsync") or not shutil.which("perl"), reason="needs rsync and perl")
def test_pubsync_exports_the_site(tmp_path):
    """Fresh-clone test 31 Dec: site/ was never exported, so 47 tests (Farmhand page, webindex's node import of
    site/query.js, farmhand deploy) failed on a clone and reviewers could not read the page code."""
    src = tmp_path / "src"
    (src / "tools").mkdir(parents=True)
    for f in ("pubsync.sh", "pubcheck.sh", "export.gitignore"):
        shutil.copy(T / f, src / "tools" / f)
    for f in ("AGENTS.md", "CLAUDE.md", "COORDINATOR.md", "BACKLOG.md", "WORKER.md", "NOTES.md", "LINES.md",
              "README.md", "LICENSE", "LICENSE-docs", "principia.py", "pyproject.toml", "principia.example.toml"):
        (src / f).write_text("x\n")
    for dd in ("docs", "principia", "tests", "work"):
        (src / dd).mkdir()
    shutil.copytree(paths.ROOT / "site", src / "site")  # the real page: pubcheck must pass on it as it is
    dst = export_repo(tmp_path)
    env = {**os.environ, "PRINCIPIA_SECRETS_FILE": "/nonexistent"}
    r = subprocess.run(["bash", str(src / "tools" / "pubsync.sh"), str(dst)], capture_output=True, text=True, env=env)
    assert r.returncode == 0, r.stdout + r.stderr
    for f in ("index.html", "app.js", "query.js", "config.js", "worker.js"):
        assert (dst / "site" / f).is_file(), f
