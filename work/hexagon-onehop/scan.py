"""Run `./p prior <arg> --json` in one process for every row (id<TAB>arg) of a TSV; saves scans/<id>.json."""
import contextlib
import io
import sys
from pathlib import Path

from principia import corpus

out = Path("work/hexagon-onehop/scans")
for line in Path(sys.argv[1]).read_text().splitlines():
    rid, arg = line.split("\t", 1)
    dest = out / f"{rid}.json"
    if dest.exists() and dest.stat().st_size:
        continue
    buf = io.StringIO()
    try:
        with contextlib.redirect_stdout(buf):
            corpus.prior_main([arg, "--n", "10", "--json", "--no-refresh"])
    except Exception as e:  # noqa: BLE001
        print(rid, "ERR", e, file=sys.stderr)
        continue
    dest.write_text(buf.getvalue())
    print(rid, "ok", flush=True)
