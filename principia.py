"""Launcher: `python3 -I principia.py <command> ...` from anywhere, no install needed.
(-I drops the script's directory from sys.path, so add the repo root explicitly; the principia/
package directory takes precedence over this file on import.)"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from principia.cli import main  # noqa: E402

if __name__ == "__main__":  # multiprocessing workers re-import this file and must not run the CLI again
    sys.exit(main())
