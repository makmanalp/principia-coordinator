"""Tiny JSON Schema validator (draft 2020-12 subset), stdlib only. validate(obj, schema) -> list of problems."""
import json
import re
from typing import Any

_JTYPES = {"string": lambda v: isinstance(v, str), "boolean": lambda v: isinstance(v, bool),
           "integer": lambda v: isinstance(v, int) and not isinstance(v, bool),
           "number": lambda v: isinstance(v, (int, float)) and not isinstance(v, bool),
           "array": lambda v: isinstance(v, list), "object": lambda v: isinstance(v, dict), "null": lambda v: v is None}


def validate(obj: Any, schema: dict[str, Any], where: str = "$") -> list[str]:
    """obj against a JSON Schema (draft 2020-12 subset: type, required, properties, enum, items, additionalProperties,
    pattern, const, contains, allOf, if/then; other keywords are annotations and ignored) -> ['$.path: problem', ...], empty when valid."""
    errs = []
    t = schema.get("type")
    if t is not None and not any(_JTYPES[x](obj) for x in ([t] if isinstance(t, str) else t)):
        return [f"{where}: expected {t}, got {type(obj).__name__}"]
    if "enum" in schema and obj not in schema["enum"]:
        errs.append(f"{where}: {obj!r} not in enum")
    if "const" in schema and obj != schema["const"]:
        errs.append(f"{where}: {obj!r} is not {schema['const']!r}")
    if "contains" in schema and isinstance(obj, list) and not any(not validate(v, schema["contains"]) for v in obj):
        errs.append(f"{where}: no item matches {json.dumps(schema['contains'], sort_keys=True)}")
    for sub in schema.get("allOf", ()):
        errs += validate(obj, sub, where)
    if "if" in schema and "then" in schema and not validate(obj, schema["if"], where):
        errs += validate(obj, schema["then"], where)
    if "pattern" in schema and isinstance(obj, str) and not re.search(schema["pattern"], obj):
        errs.append(f"{where}: {obj!r} does not match {schema['pattern']}")
    if isinstance(obj, dict):
        props = schema.get("properties", {})
        errs += [f"{where}: missing {k}" for k in schema.get("required", ()) if k not in obj]
        extra = schema.get("additionalProperties", True)
        for k, v in obj.items():
            if k in props:
                errs += validate(v, props[k], f"{where}.{k}")
            elif extra is False:
                errs.append(f"{where}: unexpected key {k}")
            elif isinstance(extra, dict):
                errs += validate(v, extra, f"{where}.{k}")
    if isinstance(obj, list) and isinstance(schema.get("items"), dict):
        for i, v in enumerate(obj):
            errs += validate(v, schema["items"], f"{where}[{i}]")
    return errs
