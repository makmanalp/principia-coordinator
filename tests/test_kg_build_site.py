"""work/kg/build_site.py builds without the untracked work/viz-ideas/ (#521: it crashed in a git worktree)."""

import json
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def test_build_without_viz_ideas(tmp_path):
    kg = tmp_path / "work" / "kg"
    kg.mkdir(parents=True)
    shutil.copy(ROOT / "work" / "kg" / "build_site.py", kg)
    (kg / "index.src.html").write_text(
        "<script>var V=/*VIEWS*/{};var R=/*ROS*/{};</script>"
    )
    data: dict[str, list[object]] = {
        k: [] for k in ("nodes", "edges", "clusters", "fields", "snap")
    }
    (kg / "data.json").write_text(json.dumps(data))
    (kg / "views.json").write_text("{}")
    r = subprocess.run(
        [sys.executable, "-I", str(kg / "build_site.py")],
        capture_output=True,
        text=True,
        cwd=tmp_path,
    )
    assert r.returncode == 0, r.stderr
    assert "without Rosetta links" in r.stderr
    assert (kg / "index.html").read_text() == "<script>var V={};var R={};</script>"
