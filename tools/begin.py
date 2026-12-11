#!/usr/bin/env python3
"""Compatibility wrapper (same arguments, same output): `principia begin ...`, code in principia/begin.py."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from principia.begin import main  # noqa: E402

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
