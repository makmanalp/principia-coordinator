"""Locking and atomic writes for shared state files (log/*.json, workers.jsonl, active.md, backlog, lines).

Read-modify-write on a shared file must hold `locked(path)` from the read to the write, and write with
`atomic_write`. Append-only files (NOTES.md, log/digest.md) are written with one O_APPEND write under ~4 KB,
which is atomic on POSIX, so they need no lock.
"""
import contextlib, os, time

try:
    import fcntl

    def _try_lock(f) -> None:
        fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)

    def _unlock(f) -> None:
        fcntl.flock(f, fcntl.LOCK_UN)
except ModuleNotFoundError:  # Windows (public CI smoke): lock the first byte of the .lock file with msvcrt
    import msvcrt

    def _try_lock(f) -> None:
        f.seek(0)
        msvcrt.locking(f.fileno(), msvcrt.LK_NBLCK, 1)

    def _unlock(f) -> None:
        f.seek(0)
        msvcrt.locking(f.fileno(), msvcrt.LK_UNLCK, 1)


@contextlib.contextmanager
def locked(path, timeout=30.0):
    """Exclusive flock on <path>.lock (blocking up to `timeout` s). Not re-entrant: do not nest on one path."""
    path = str(path)
    os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
    with open(path + ".lock", "a+") as lf:
        t0 = time.time()
        while True:
            try:
                _try_lock(lf)
                break
            except OSError:
                if time.time() - t0 > timeout:
                    raise TimeoutError(f"could not lock {path} within {timeout:g}s: {path}.lock is held by another process")
                time.sleep(0.05)
        try:
            yield
        finally:
            _unlock(lf)


def atomic_write(path, text):
    """Write `text` to <path>.tmp-<pid>, then os.replace: readers never see a partial file."""
    path = str(path)
    tmp = f"{path}.tmp-{os.getpid()}"
    with open(tmp, "w") as f:
        f.write(text)
    os.replace(tmp, path)
