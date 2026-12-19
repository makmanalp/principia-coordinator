"""Shim: moved to principia.litkit.credibility (the module object is aliased, so private names and monkeypatching still work)."""
import sys
from principia.litkit import credibility as _m
sys.modules[__name__] = _m
