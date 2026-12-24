"""Every skill in skills/ has frontmatter and is linked into both agent skill folders and the public export."""

from __future__ import annotations

import os
import pathlib
import re

import pytest

ROOT = pathlib.Path(__file__).resolve().parent.parent
SKILLS = sorted(p.name for p in (ROOT / "skills").iterdir() if p.is_dir())


def test_lean_skill_present() -> None:
    assert "lean" in SKILLS


@pytest.mark.parametrize("name", SKILLS)
def test_frontmatter(name: str) -> None:
    text = (ROOT / "skills" / name / "SKILL.md").read_text()
    m = re.match(r"---\n(.*?)\n---\n", text, re.S)
    assert m, "missing frontmatter"
    fields = dict(line.split(": ", 1) for line in m.group(1).splitlines())
    assert fields["name"] == name
    assert 0 < len(fields["description"]) <= 1024


@pytest.mark.parametrize("name", SKILLS)
@pytest.mark.parametrize("home", [".claude", ".agents"])
def test_mirrored_by_relative_link(name: str, home: str) -> None:
    link = ROOT / home / "skills" / name
    assert link.is_symlink()
    assert os.readlink(link) == f"../../skills/{name}"


@pytest.mark.parametrize("name", SKILLS)
def test_local_links_resolve(name: str) -> None:
    base = ROOT / "skills" / name
    for f in base.rglob("*.md"):
        for target in re.findall(r"\]\(([^)#:]+)\)", f.read_text()):
            assert (f.parent / target).exists(), f"{f}: {target}"


def test_pubsync_links_every_skill() -> None:
    assert 'for d in "$SRC"/skills/*/' in (ROOT / "tools" / "pubsync.sh").read_text()
