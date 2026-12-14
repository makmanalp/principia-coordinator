"""python3 -m principia.controls <command>: standalone entry (no principia.toml, credentials or log/)."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))

from principia.controls.cli import main  # noqa: E402

sys.exit(main())
