"""One rule for worker pools: never fork."""

import multiprocessing
from multiprocessing.context import BaseContext


def pool_context() -> BaseContext:
    """Start method for a worker pool. A parent with any live thread (pytest-xdist; system libraries) can hand a forked
    child a held lock. forkserver forks from a single-threaded helper; Windows only has spawn. Workers inherit no
    globals or later environment changes: pass what they need in the arguments, and keep everything picklable."""
    methods = multiprocessing.get_all_start_methods()
    return multiprocessing.get_context(
        "forkserver" if "forkserver" in methods else "spawn"
    )
