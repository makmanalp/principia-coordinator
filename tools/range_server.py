"""A static file server with HTTP Range support, for testing the search page (`python -m http.server` has none).

  python3 -I tools/range_server.py ROOT [--port N] [--log FILE] [--mount NAME=DIR ...]

Serves ROOT on 127.0.0.1; `--mount out=/some/dir` also serves that folder under /out/. Every request is appended to
--log as one line: status, bytes sent, path, Range header. Stop it by pid.
"""

from __future__ import annotations

import argparse
import functools
import http.server
import os
import re
import sys
from typing import Any, BinaryIO

RANGE = re.compile(r"bytes=(\d*)-(\d*)\Z")


def parse_range(header: str, size: int) -> tuple[int, int] | None:
    """A single `bytes=` range -> (first, last) within a file of `size` bytes; None when unsatisfiable or not understood."""
    m = RANGE.match(header.strip())
    if not m or not (m[1] or m[2]):
        return None
    if not m[1]:  # suffix form: the last N bytes
        first, last = max(0, size - int(m[2])), size - 1
    else:
        first, last = int(m[1]), min(int(m[2]), size - 1) if m[2] else size - 1
    return (first, last) if 0 <= first <= last else None


class Handler(http.server.SimpleHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    mounts: dict[str, str] = {}
    log_path: str | None = None
    extensions_map = {
        **http.server.SimpleHTTPRequestHandler.extensions_map,
        ".mjs": "text/javascript",
        ".js": "text/javascript",
        ".wasm": "application/wasm",
    }

    def translate_path(self, path: str) -> str:
        head, _, tail = path.lstrip("/").partition("/")
        if head in self.mounts:
            saved, self.directory = self.directory, self.mounts[head]
            try:
                return super().translate_path("/" + tail)
            finally:
                self.directory = saved
        return super().translate_path(path)

    def note(self, status: int, sent: int) -> None:
        if self.log_path:
            with open(self.log_path, "a", encoding="utf-8") as f:
                f.write(
                    f"{status}\t{sent}\t{self.path}\t{self.headers.get('Range', '')}\n"
                )

    def log_message(self, format: str, *args: Any) -> None:  # noqa: A002
        pass

    def send_head(self) -> BinaryIO | None:
        self._left: int | None = None
        header = self.headers.get("Range")
        path = self.translate_path(self.path)
        if header is None or not os.path.isfile(path):
            f = super().send_head()
            self.note(200 if f else 404, os.fstat(f.fileno()).st_size if f else 0)
            return f
        size = os.path.getsize(path)
        span = parse_range(header, size)
        if span is None:
            self.send_response(416)
            self.send_header("Content-Range", f"bytes */{size}")
            self.send_header("Content-Length", "0")
            self.end_headers()
            self.note(416, 0)
            return None
        first, last = span
        f = open(path, "rb")
        f.seek(first)
        self._left = last - first + 1
        self.send_response(206)
        self.send_header("Content-Type", self.guess_type(path))
        self.send_header("Content-Range", f"bytes {first}-{last}/{size}")
        self.send_header("Content-Length", str(self._left))
        self.send_header("Accept-Ranges", "bytes")
        self.end_headers()
        self.note(206, self._left)
        return f

    def copyfile(self, source: Any, outputfile: Any) -> None:
        if self._left is None:
            super().copyfile(source, outputfile)
            return
        left = self._left
        while left > 0 and (chunk := source.read(min(left, 1 << 16))):
            outputfile.write(chunk)
            left -= len(chunk)


def server(
    root: str,
    port: int = 0,
    mounts: dict[str, str] | None = None,
    log: str | None = None,
) -> http.server.ThreadingHTTPServer:
    handler = type(
        "Bound", (Handler,), {"mounts": mounts or {}, "log_path": log}
    )  # per-server settings
    return http.server.ThreadingHTTPServer(
        ("127.0.0.1", port), functools.partial(handler, directory=root)
    )


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("root")
    ap.add_argument("--port", type=int, default=8765)
    ap.add_argument("--log")
    ap.add_argument("--mount", action="append", default=[], metavar="NAME=DIR")
    a = ap.parse_args(argv)
    mounts = dict(m.split("=", 1) for m in a.mount)
    srv = server(a.root, a.port, mounts, a.log)
    print(f"http://127.0.0.1:{srv.server_address[1]}/", flush=True)
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
