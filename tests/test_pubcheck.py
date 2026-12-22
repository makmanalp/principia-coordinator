"""tools/pubcheck.sh (shared scan), the export pre-commit hook, ./p pub refusals, tools/sparse.sh. No network, no push."""
import os
import pathlib
import shutil
import subprocess

import pytest

from principia import paths, pub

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
    for rel in ("log/active.md", "work/x/paper.pdf", "work/library/k/text.txt", "work/corpus/a.sqlite3", "work/data/x.bin"):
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
    for f in ("pubsync.sh", "pubcheck.sh"):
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
