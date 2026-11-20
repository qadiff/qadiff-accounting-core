#!/usr/bin/env python3
"""Validate the schema and executable examples; install requirements-dev.txt first."""
import copy
import json
import subprocess
from pathlib import Path
from jsonschema import Draft202012Validator

root = Path(__file__).resolve().parents[1]
schema = json.loads((root / "contracts/v1.schema.json").read_text())
Draft202012Validator.check_schema(schema)
validator = Draft202012Validator(schema)


def run(raw):
    completed = subprocess.run([str(root / ".lake/build/bin/accounting-core")], input=raw,
                               text=True, capture_output=True, check=True, timeout=30)
    return json.loads(completed.stdout)


for name, valid in [("calculate", None), ("check", True), ("check-wrong", False)]:
    request = json.loads((root / f"examples/{name}.json").read_text())
    validator.validate(request)
    response = run(json.dumps(request))
    assert response["ok"]
    if valid is not None:
        assert response["valid"] == valid

base = json.loads((root / "examples/calculate.json").read_text())
cases = []
for field, values in [
    ("protocolVersion", [(1.0, True), (1.1, False), (True, False)]),
    ("scale", [(2.0, True), (2.5, False), (19, False)]),
    ("account", [("\x0baccount", False), ("account\x0c", False), ("cash\n", False)]),
    ("amount", [("100\n", False)]),
]:
    for value, expected in values:
        candidate = copy.deepcopy(base)
        target = {
            "protocolVersion": candidate,
            "scale": candidate["input"]["units"][1],
            "account": candidate["input"]["opening"][0],
            "amount": candidate["input"]["opening"][0],
        }[field]
        target[field] = value
        cases.append((json.dumps(candidate), expected))
cases.append((json.dumps(base).replace('"scale": 2', '"scale": 20e-1'), True))
for raw, expected in cases:
    assert validator.is_valid(json.loads(raw)) == expected, raw
    assert run(raw)["ok"] == expected, raw

print(f"Schema conformance, 3 executable examples and {len(cases)} boundary cases passed.")
