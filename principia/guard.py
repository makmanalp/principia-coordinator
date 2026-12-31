"""Resource guards (stdlib only): a per-process memory cap and a free-disk floor.

  limit_memory(mb)        RLIMIT_AS soft cap where the kernel enforces it (Linux); a no-op on macOS
  rss_mb()                peak resident set size of this process in MB (resource.getrusage)
  check_disk(path, gb)    raise DiskLow if the volume holding `path` has less than `gb` GB free
  Watch(max_mb, min_gb)   call it once per work item; every `every` items it checks the RSS peak (and the disk
                          at most every `disk_every` s) and raises MemoryCap / DiskLow with a clear message

Defaults (the incident of 14 Dec: one Python process at 2.55 GB, swap at 8 GB, disk full, reboot): processes stay
under ~3 GB (MAX_MEM_MB) and long jobs refuse to start below 1 GB free (MIN_FREE_GB).
"""
from __future__ import annotations

import os
import shutil
import sys
import time
from principia import flags

try:
    import resource
except ImportError:  # Windows: no memory cap, no RSS peak
    resource = None

MAX_MEM_MB = 3000
MIN_FREE_GB = 1.0


class GuardError(RuntimeError):
    """A resource guard tripped; the message says which and what to do."""


class MemoryCap(GuardError):
    pass


class DiskLow(GuardError):
    pass


def rss_mb():
    """Peak RSS of this process in MB (ru_maxrss is bytes on macOS, KB on Linux)."""
    if resource is None:
        return 0.0
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return r / (1 << 20) if sys.platform == "darwin" else r / 1024


def limit_memory(mb):
    """Soft RLIMIT_AS at `mb` MB on Linux (allocations beyond it raise MemoryError). macOS ignores RLIMIT_AS,
    so there the Watch's RSS check is the only cap. Returns True when a limit was set."""
    if resource is None or not mb or sys.platform == "darwin" or not hasattr(resource, "RLIMIT_AS"):
        return False
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    want = int(mb) << 20
    if hard != resource.RLIM_INFINITY:
        want = min(want, hard)
    try:
        resource.setrlimit(resource.RLIMIT_AS, (want, hard))
    except (ValueError, OSError):
        return False
    return True


def cap_kind():
    """'AS' where RLIMIT_AS is enforced (Linux), else None.  macOS refuses setrlimit for AS and DATA
    (checked on Darwin 24: 'current limit exceeds maximum limit'), so there callers fall back to polling RSS."""
    if resource is None or sys.platform == "darwin" or not hasattr(resource, "RLIMIT_AS"):
        return None
    return "AS"


def mem_mb_from_gb(gb):
    """--mem-gb N -> MB (0 or None = no cap)."""
    return int(float(gb) * 1000) if gb else 0


MEMORY_CAP = "memory cap exceeded"  # shared prefix: the RSS poll (macOS, everywhere) and RLIMIT_AS (Linux) both say it


def rlimit_message(mb):
    """What a MemoryError under the RLIMIT_AS cap reports (Linux); same prefix as the RSS-poll message."""
    cap = " %d MB" % mb if mb else ""
    return "%s (RLIMIT_AS%s): use a smaller --chunk, or raise --mem-gb (0 = no cap)" % (MEMORY_CAP, cap)


def MEMORY_HINT(mb):
    return "memory cap %d MB reached (rlimit/RSS); rerun with a larger --mem-gb (0 = no cap) or smaller chunks" % mb


def free_gb(path="."):
    fake = flags.get("PRINCIPIA_TEST_FREE_GB")  # set by tests/conftest.py so tests never depend on the real disk
    if fake:
        return float(fake)
    return shutil.disk_usage(path).free / (1 << 30)


def check_disk(path=".", min_gb=MIN_FREE_GB, what="refusing to start"):
    """Raise DiskLow when the volume holding `path` has less than `min_gb` GB free."""
    if not min_gb:
        return
    p = path
    while p and not os.path.exists(p):          # an output dir that does not exist yet: check its parent
        p = os.path.dirname(os.path.abspath(p))
    f = free_gb(p or ".")
    if f < min_gb:
        raise DiskLow("%s: only %.2f GB free on the volume of %s (need >= %g GB; free space, or lower "
                      "--min-free-gb knowingly)" % (what, f, p, min_gb))


class Watch:
    """Per-item guard: `w()` in the hot loop.  Checks the RSS peak every `every` calls, the disk every
    `disk_every` seconds (both cheap syscalls)."""

    def __init__(self, max_mb=MAX_MEM_MB, min_gb=MIN_FREE_GB, path=".", every=256, disk_every=5.0, label=""):
        self.max_mb, self.min_gb, self.path = max_mb, min_gb, path
        self.every, self.disk_every, self.label = every, disk_every, label
        self.n, self._next_disk = 0, 0.0

    def __call__(self):
        self.n += 1
        if self.n % self.every:
            return
        self.check()

    def check(self):
        if self.max_mb:
            m = rss_mb()
            if m > self.max_mb:
                raise MemoryCap("%s%s (RSS %.0f MB > --max-mem-mb %d) after %d items; aborted cleanly. Use a "
                                "smaller --chunk (or fewer --samples) instead of raising the cap (--mem-gb N; 0 = no cap)"
                                % (self.label + ": " if self.label else "", MEMORY_CAP, m, self.max_mb, self.n))
        now = time.monotonic()
        if self.min_gb and now >= self._next_disk:
            self._next_disk = now + self.disk_every
            check_disk(self.path, self.min_gb, what=(self.label + ": " if self.label else "") + "aborted mid-run")
