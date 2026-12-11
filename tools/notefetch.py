#!/usr/bin/env python3
"""Compatibility wrapper (same arguments, same output): `principia notes ...`, code in principia/notefetch.py."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
from principia.notefetch import main  # noqa: E402

if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
