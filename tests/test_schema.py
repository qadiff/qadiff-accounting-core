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
                        ("calculate-statements", None), ("calculate-rate", None), ("calculate-closing", None),
                        ("calculate-register", None), ("calculate-expressions", None),
                        ("calculate-worksheet", None), ("calculate-entry-totals", None),
                        ("calculate-cost-volume-profit", None)):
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

    verify_registers(agree)


def verify_registers(agree):
    example = json.loads((ROOT / "examples/calculate-register.json").read_text(encoding="utf-8"))

    def variant(path, value=None, *, drop=False, base=example):
        """Copy of base with the value at `path` replaced (or removed)."""
        candidate = copy.deepcopy(base)
        target = candidate
        for step in path[:-1]:
            target = target[step]
        if drop:
            del target[path[-1]]
        else:
            target[path[-1]] = value
        return json.dumps(candidate)

    register, first, opening = ["register"], ["register", "events", 1], ["register", "events", 0]
    for path, value, valid in (
        (opening + ["amount"], "1" * 64, True), (opening + ["amount"], "1" * 65, False),
        (opening + ["amount"], "01", False),
        (opening + ["amount"], "100\n", False), (opening + ["amount"], 100, False),
        (register + ["rounding"], "floor", True), (register + ["rounding"], "halfEven", False),
        (register + ["rounding"], {"mode": "floor", "scale": 0}, False),
        (register + ["method"], "movingAverage", True), (register + ["method"], "lifo", False),
        (register + ["type"], "ledger", False), (register + ["type"], "payables", False),
        (register + ["unit"], {"id": "USD", "scale": 18}, True), (register + ["unit"], {"id": "USD", "scale": 19}, False),
        (register + ["surprise"], 1, False), (register + ["asOfDay"], 1, False),
        (register + ["accounts"], {"control": "inventory"}, False),
        (register + ["accounts"], {"control": "inventory", "openingOffset": "o", "gain": "g"}, False),
        (first + ["surprise"], "x", False), (first + ["kind"], "receipt", False), (first + ["kind"], "adjust", False),
        (first + ["offset"], "", False), (first + ["offset"], 5, False),
        (register + ["external"], [{"account": "inventory", "amount": "5"}], True),
        (register + ["external"], [{"account": "inventory", "amount": "5", "x": 1}], False),
        (register + ["external"], [{"account": "inventory", "amount": "1" * 65}], False),
        (register + ["external"], [{"account": f"a{i}", "amount": "0"} for i in range(11)], False),
        (register + ["events"], [], True), (register + ["events"], {}, False),
        (["operation"], "calculateRegisters", False), (["input"], {}, False),
    ):
        agree(variant(path, value), valid)
    agree(variant(first + ["offset"], drop=True), False)
    agree(variant(register + ["external"], drop=True), True)
    agree(variant(register + ["method"], drop=True), False)

    receipt = example["register"]["events"][2]
    for count, valid in ((1000, True), (1001, False)):
        events = [dict(receipt, id=f"r{i}", quantity="1", amount="1") for i in range(count)]
        agree(variant(register + ["events"], events), valid)

    documents = {"type": "receivables", "unit": {"id": "USD", "scale": 2}, "accounts": {"control": "ar", "openingOffset": "o"},
                 "events": [{"id": "i1", "kind": "invoice", "party": "p", "document": "d", "amount": "100", "offset": "s",
                             "dueDay": 5}]}
    base = {"protocolVersion": 1, "operation": "calculateRegister", "register": documents}
    agree(json.dumps(base), True)
    for path, value, valid in (
        (register + ["asOfDay"], 3652058, True), (register + ["asOfDay"], 3652059, False),
        (register + ["asOfDay"], -1, False), (register + ["asOfDay"], 1.5, False), (register + ["asOfDay"], 2.0, True),
        (register + ["asOfDay"], "3", False), (register + ["events", 0, "dueDay"], 3652059, False),
        (register + ["events", 0, "dueDay"], 0, True), (register + ["type"], "payables", True),
        (register + ["events", 0, "kind"], "payment", False), (register + ["events", 0, "kind"], "opening", False),
        (register + ["rounding"], "floor", False), (register + ["method"], "fifo", False),
    ):
        agree(variant(path, value, base=base), valid)
    agree(variant(register + ["events", 0, "offset"], drop=True, base=base), False)

    assets = {"type": "assets", "unit": {"id": "JPY", "scale": 0}, "rounding": "floor",
              "accounts": {"cost": "c", "accumulated": "a", "gain": "g", "loss": "l", "openingOffset": "o"},
              "events": [{"id": "q", "kind": "acquire", "item": "x", "amount": "100", "residual": "0", "life": 3, "offset": "cash"},
                         {"id": "d", "kind": "depreciate", "item": "x", "periods": 1, "offset": "e"},
                         {"id": "s", "kind": "dispose", "item": "x", "proceeds": "0", "offset": "cash", "amount": "10"}]}
    base = {"protocolVersion": 1, "operation": "calculateRegister", "register": assets}
    agree(json.dumps(base), True)
    for path, value, valid in (
        (register + ["events", 0, "life"], 1200, True), (register + ["events", 0, "life"], 0, False),
        (register + ["events", 0, "life"], 1201, False), (register + ["events", 0, "life"], 2.5, False),
        (register + ["events", 1, "periods"], 0, False), (register + ["events", 1, "periods"], 1201, False),
        (register + ["events", 1, "periods"], 2.0, True), (register + ["events", 2, "amount"], "100", True),
        (register + ["events", 2, "amount"], 10, False),
        (register + ["events", 0, "kind"], "opening", False), (register + ["rounding"], "ceiling", True),
    ):
        agree(variant(path, value, base=base), valid)
    agree(variant(register + ["events", 2, "amount"], drop=True, base=base), True)
    agree(variant(register + ["events", 0, "residual"], drop=True, base=base), False)


def verify_expressions(core, validator):
    """Expression requests that the schema and Core both accept or both reject."""
    def agree(raw, expected):
        assert validator.is_valid(json.loads(raw)) is expected, raw
        assert core.submit(raw)["ok"] is expected, raw

    example = json.loads((ROOT / "examples/calculate-expressions.json").read_text(encoding="utf-8"))
    plain = {"protocolVersion": 1, "operation": "calculateExpressions", "expressions": [{"id": "e", "tokens": ["1"]}]}
    for request, valid in (
        (plain, True),
        (dict(plain, expressions=[{"id": "e", "tokens": ["1"], "extra": 1}]), False),
        (dict(plain, expressions=[{"id": "e", "tokens": [""]}]), False),
        (dict(plain, expressions=[{"id": "e", "tokens": ["9" * 1024]}]), True),
        (dict(plain, expressions=[{"id": "e", "tokens": ["-" + "9" * 1023]}]), True),
        (dict(plain, expressions=[{"id": "e", "tokens": ["9" * 1025]}]), False),
        (dict(plain, expressions=[{"id": "e", "tokens": ["9" * 300 + "\n"]}]), False),
        # A token that starts with a digit, or with a sign and more characters, must be a canonical integer.
        *((dict(plain, expressions=[{"id": "e", "tokens": [token]}]), False)
          for token in ("01", "+1", "-0", "3.5", "1e3", "-x", "+\n")),
        (dict(plain, expressions=[{"id": "e", "tokens": ["-12", "3", "-"]}]), True),
        (dict(plain, expressions=[{"id": "e", "tokens": ["1"], "rounding": {"mode": "floor", "scale": 19}}]), False),
        (dict(plain, expressions=[{"id": " e", "tokens": ["1"]}]), False),
        (dict(plain, ledger={"input": example["ledger"]["input"], "unit": "JPY"}), False),
        (dict(example, unknown=True), False),
    ):
        agree(json.dumps(request), valid)


def verify_worksheets(core, validator):
    """Worksheet, entry-total and cost-volume-profit requests that the schema and Core both accept or both reject."""
    def agree(request, expected):
        raw = json.dumps(request)
        assert validator.is_valid(json.loads(raw)) is expected, raw
        assert core.submit(raw)["ok"] is expected, raw

    def core_only(request):
        """Valid for the schema; Core rejects it because the rule spans several records."""
        raw = json.dumps(request)
        assert validator.is_valid(json.loads(raw)), raw
        assert core.submit(raw)["ok"] is False, raw

    def load(name):
        return json.loads((ROOT / f"examples/{name}.json").read_text(encoding="utf-8"))

    worksheet, totals, cvp = (load(n) for n in ("calculate-worksheet", "calculate-entry-totals",
                                                "calculate-cost-volume-profit"))
    for adjusting, valid in (([], True), (["e4", "e4"], False), (["e4"], True),
                             ("e4", False), ([""], False), ([" e4"], False)):
        agree(dict(worksheet, adjustingEntries=adjusting), valid)
    agree({k: v for k, v in worksheet.items() if k != "adjustingEntries"}, False)
    agree(dict(worksheet, surprise=1), False)
    core_only(dict(worksheet, adjustingEntries=["unknown"]))
    core_only(dict(worksheet, reporting={"accounts": [], "cashAllocations": []}))  # classification missing
    agree({k: v for k, v in totals.items() if k != "units"}, False)
    agree(dict(totals, units=[]), False)
    agree(dict(totals, entries=[]), True)
    agree(dict(totals, entries=[{"id": "x", "postings": []}]), False)
    core_only(dict(totals, entries=[totals["entries"][0], totals["entries"][0]]))  # duplicate entry id
    core_only(dict(totals, units=[totals["units"][0], totals["units"][0]]))  # duplicate unit
    agree(dict(totals, surprise=1), False)
    for field, value, valid in (
        ("price", "9" * 64, True), ("price", "9" * 65, False), ("price", "-" + "9" * 63, True),
        ("price", "-" + "9" * 64, False), ("price", "01", False), ("price", "-0", False), ("price", 5, False),
        ("variableCost", "0", True), ("variableCost", "1" * 65, False),
        ("fixedCost", "-5", True), ("fixedCost", "1" * 65, False),
        ("maxQuantity", 0, True), ("maxQuantity", 2.0, True), ("maxQuantity", 100000, True),
        ("maxQuantity", 100001, False), ("maxQuantity", -1, False), ("maxQuantity", 1.5, False),
        ("maxQuantity", "5", False),
        ("rounding", {"mode": "floor", "scale": 18}, True), ("rounding", {"mode": "floor", "scale": 19}, False),
        ("rounding", {"mode": "halfEven", "scale": 0}, False), ("rounding", "floor", False),
    ):
        agree(dict(cvp, **{field: value}), valid)
    agree({k: v for k, v in cvp.items() if k != "rounding"}, False)
    agree(dict(cvp, surprise=1), False)


def main():
    schema = json.loads((ROOT / "contracts/v1.schema.json").read_text(encoding="utf-8"))
    Draft202012Validator.check_schema(schema)
    validator = Draft202012Validator(schema)
    core = CoreProcess()
    verify_examples(core, validator)
    example_count = core.calls
    verify_boundaries(core, validator)
    verify_expressions(core, validator)
    verify_worksheets(core, validator)
    print(f"Schema conformance, {example_count} executable examples and "
          f"{core.calls - example_count} boundary cases passed.")


if __name__ == "__main__":
    main()
