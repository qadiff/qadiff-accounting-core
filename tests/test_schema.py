#!/usr/bin/env python3
"""Validate the schema and executable examples; install requirements-dev.txt first."""
import copy
import json

from jsonschema import Draft202012Validator

from core_process import CoreProcess, ROOT, expect_verdict


def verify_examples(core, validator):
    checked_operations = {
        "calculateStatements": "checkStatements", "calculateRate": "checkRate", "calculateClosing": "checkClosing",
    }
    for name, valid in (("calculate", None), ("check", True), ("check-wrong", False),
                        ("calculate-statements", None), ("calculate-rate", None), ("calculate-closing", None)):
        raw = (ROOT / f"examples/{name}.json").read_text(encoding="utf-8")
        request = json.loads(raw)
        validator.validate(request)
        response = core.submit(raw)
        if valid is None:
            assert response["ok"] is True, (name, response)
        else:
            expect_verdict(response, valid=valid)
        if request["operation"] in checked_operations:
            candidate = dict(request, operation=checked_operations[request["operation"]], result=response["result"])
            validator.validate(candidate)
            expect_verdict(core.submit_json(candidate), valid=True)


def verify_boundaries(core, validator):
    base = json.loads((ROOT / "examples/calculate.json").read_text(encoding="utf-8"))
    candidate = copy.deepcopy(base)
    unit = candidate["input"]["units"][1]
    posting = candidate["input"]["opening"][0]

    def agree(raw, expected):
        assert validator.is_valid(json.loads(raw)) is expected, raw
        assert core.submit(raw)["ok"] is expected, raw

    groups = (
        (candidate, "protocolVersion", [(1.0, True), (1.1, False), (True, False)]),
        (unit, "scale", [(2.0, True), (2.5, False), (19, False)]),
        (posting, "account", [("\x0baccount", False), ("account\x0c", False), ("cash\n", False)]),
        (posting, "amount", [("100\n", False)]),
    )
    for target, field, examples in groups:
        original = target[field]
        for value, expected in examples:
            target[field] = value
            agree(json.dumps(candidate), expected)
        target[field] = original

    # Exercise the exponent spelling itself instead of normalizing it through Python first.
    raw = json.dumps(base)
    scientific = raw.replace('"scale": 2', '"scale": 20e-1', 1)
    assert scientific != raw
    agree(scientific, True)

    rate = json.loads((ROOT / "examples/calculate-rate.json").read_text(encoding="utf-8"))
    for key, value, valid in (("denominator", "0", False), ("denominator", "01", False),
                              ("sourceScale", 18, True), ("sourceScale", 19, False),
                              ("rounding", {"mode": "towardZero", "scale": 0}, True),
                              ("rounding", {"mode": "floor", "scale": 19}, False),
                              ("rounding", {"mode": "halfEven", "scale": 4}, False)):
        variant = dict(rate, input=dict(rate["input"], **{key: value}))
        agree(json.dumps(variant), valid)

    closing = json.loads((ROOT / "examples/calculate-closing.json").read_text(encoding="utf-8"))
    for key, value, valid in (("temporaryAccounts", [], True), ("temporaryAccounts", ["revenue", "revenue"], False),
                              ("clearingAccount", 0, False), ("entryId", "", False)):
        agree(json.dumps(dict(closing, closing=dict(closing["closing"], **{key: value}))), valid)


def main():
    schema = json.loads((ROOT / "contracts/v1.schema.json").read_text(encoding="utf-8"))
    Draft202012Validator.check_schema(schema)
    validator = Draft202012Validator(schema)
    core = CoreProcess()
    verify_examples(core, validator)
    example_count = core.calls
    verify_boundaries(core, validator)
    print(f"Schema conformance, {example_count} executable examples and "
          f"{core.calls - example_count} boundary cases passed.")


if __name__ == "__main__":
    main()
