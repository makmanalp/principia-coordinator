"""Shim: moved to principia.litkit.idents (the module object is aliased, so private names and monkeypatching still work)."""
import sys
from principia.litkit import idents as _m
sys.modules[__name__] = _m
