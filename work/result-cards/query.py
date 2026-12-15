#!/usr/bin/env python3
"""Filter result cards: thin wrapper over principia.cards (same as `./p lit cards`). Run from the repo root."""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
from principia import cards
sys.exit(cards.main(sys.argv[1:] if "--file" in sys.argv else ["--file", os.path.join(os.path.dirname(os.path.abspath(__file__)), "cards.jsonl")] + sys.argv[1:]))
