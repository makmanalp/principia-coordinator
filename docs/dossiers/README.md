# Dossiers

A dossier is the one-page state of a research line (target, what was tried and why it died, the open frontier, evidence ids), so a new worker reads it instead of replaying the history.
Format: ~40 lines, sections Target / Tried / Open frontier / Evidence; every claim labelled Proved (Lean, file), Computed, Hoped or Obstruction; note ids as `n-...`.
File name = line id (`H1.md`). The coordinator names the dossier in the spawn brief (docs/SPAWN-TEMPLATE.md, item 4).
Workers read it first and, at finish, add a short dated diff (new result, new dead end, changed frontier); never rewrite the history above it.
Keep it under ~60 lines: demote stale items to one line each.
