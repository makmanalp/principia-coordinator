"""Build properties.jsonl and the table block of CATALOGUE.md from rows.txt. Stdlib only."""
from __future__ import annotations

import json
from pathlib import Path

HERE = Path(__file__).parent
FIELDS = ["id", "object", "shape", "status", "source", "world_blind", "distinguishing_feature", "statement"]
# optional 9th field (Pandoro183): "verdict ; script ; note" from the replay in replay/ (rows.py, controls.py)
REPLAY = "replay"
# v2 (Dingus144): pairs.jsonl holds same-witness pairs across routes; build.py validates it and fills V2.md
PAIR_FIELDS = ["id", "witness", "row_a", "row_b", "routes", "joint_statement", "hypotheses", "sources",
               "plus_one_essential", "test_result", "status"]


def build_pairs() -> None:
    src, v2 = HERE / "pairs.jsonl", HERE / "V2.md"
    if not src.exists():
        return
    pairs = [json.loads(line) for line in src.read_text().splitlines() if line.strip()]
    for pr in pairs:
        missing = [f for f in PAIR_FIELDS if f not in pr]
        if missing:
            raise SystemExit(f"pair {pr.get('id')}: missing {missing}")
    out = ["| id | witness | rows | routes | joint statement | where +1 enters | test | status |", "|---|---|---|---|---|---|---|---|"]
    for pr in pairs:
        out.append(
            f"| {pr['id']} | {pr['witness']} | {pr['row_a']} x {pr['row_b']} | {'; '.join(pr['routes'])} | "
            f"{pr['joint_statement']} | {pr['plus_one_essential']} | {pr['test_result']} | {pr['status']} |"
        )
    print(f"{len(pairs)} pairs")
    if v2.exists():
        text = v2.read_text()
        start, end = "<!-- PAIRS START -->", "<!-- PAIRS END -->"
        if start in text and end in text:
            i, j = text.index(start), text.index(end)
            v2.write_text(text[: i + len(start)] + "\n" + "\n".join(out) + "\n" + text[j:])


def main() -> None:
    rows = []
    for line in (HERE / "rows.txt").read_text().splitlines():
        if not line.strip():
            continue
        parts = line.split("|")
        # the status field may contain "|" inside an absolute value; rejoin the middle
        if len(parts) not in (len(FIELDS), len(FIELDS) + 1):
            raise SystemExit(f"bad row ({len(parts)} fields): {line[:60]}")
        row: dict = dict(zip(FIELDS, (p.strip() for p in parts[: len(FIELDS)])))
        if len(parts) > len(FIELDS):
            v, script, note = (x.strip() for x in (parts[-1].split(";", 2) + ["", ""])[:3])
            row[REPLAY] = {"verdict": v, "script": script, "note": note}
        row["world_blind"] = row["world_blind"] == "T"
        rows.append(row)
    order = ["id", "statement", "object", "status", "source", "shape", "world_blind", "distinguishing_feature", REPLAY]
    with (HERE / "properties.jsonl").open("w") as fh:
        for row in rows:
            fh.write(json.dumps({k: row[k] for k in order if k in row}, ensure_ascii=False) + "\n")
    out = ["| id | property (object) | status and source | shape | 3x+5 filter |", "|---|---|---|---|---|"]
    for row in rows:
        flag = "world-blind" if row["world_blind"] else "**sees 3x+1**"
        if REPLAY in row:
            flag += f" (replay: {row[REPLAY]['verdict']})"
        out.append(
            f"| {row['id']} | {row['statement']} *({row['object']})* | {row['status']}; {row['source']} | "
            f"{row['shape']} | {flag}: {row['distinguishing_feature']} |"
        )
    text = (HERE / "CATALOGUE.md").read_text()
    start, end = "<!-- TABLE START -->", "<!-- TABLE END -->"
    i, j = text.index(start), text.index(end)
    (HERE / "CATALOGUE.md").write_text(text[: i + len(start)] + "\n" + "\n".join(out) + "\n" + text[j:])
    blind = sum(r["world_blind"] for r in rows)
    print(f"{len(rows)} rows, {blind} world-blind, {len(rows) - blind} see 3x+1")
    counts: dict[str, int] = {}
    for r in rows:
        if REPLAY in r:
            counts[r[REPLAY]["verdict"]] = counts.get(r[REPLAY]["verdict"], 0) + 1
    if counts:
        print("replay:", ", ".join(f"{k} {v}" for k, v in sorted(counts.items())))
    build_pairs()


if __name__ == "__main__":
    main()
