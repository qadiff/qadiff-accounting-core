#!/usr/bin/env python3
"""Executable protocol tests with an independent Python integer oracle and mutations."""
import argparse
import copy
import json
import random
from collections import defaultdict

from core_process import CoreProcess, DEFAULT_BINARY, ROOT, expect_rejection, expect_verdict


def posting_key(posting):
    return posting["account"], posting["unit"]


def oracle(data):
    opening_by_key = {posting_key(p): int(p["amount"]) for p in data["opening"]}
    journal = defaultdict(list)
    for entry in data["entries"]:
        for p in entry["postings"]:
            journal[posting_key(p)].append(int(p["amount"]))
    rows, carry = [], []
    for key in sorted(opening_by_key.keys() | journal.keys()):
        account, unit = key
        opening = opening_by_key.get(key, 0)
        amounts = journal.get(key, ())
        debit = sum(n for n in amounts if n > 0)
        credit = -sum(n for n in amounts if n < 0)
        # Check closing independently of how the model derives it from turnover.
        closing = opening + sum(amounts)
        rows.append(dict(account=account, unit=unit, opening=str(opening), debit=str(debit),
                         credit=str(credit), closing=str(closing)))
        if closing:
            carry.append(dict(account=account, unit=unit, amount=str(closing)))
    return dict(rows=rows, carryForward=carry)


def calculate(core, data):
    response = core.request("calculate", data)
    assert response["ok"] is True, response
    return response["result"]


def check(core, data, result, *, valid, errors=None):
    expect_verdict(core.request("check", data, result), valid=valid, errors=errors)


def verify_result_comparison(core, sample, expected):
    check(core, sample, expected, valid=True)
    check(core, sample, calculate(core, sample), valid=True)
    permuted = {key: list(reversed(value)) for key, value in expected.items()}
    check(core, sample, permuted, valid=True)

    # Compensating errors preserve total balance or closing, while changing the report.
    changed_closing = copy.deepcopy(expected)
    changed_closing["rows"][0]["closing"] = str(int(changed_closing["rows"][0]["closing"]) + 1)
    changed_closing["rows"][1]["closing"] = str(int(changed_closing["rows"][1]["closing"]) - 1)
    check(core, sample, changed_closing, valid=False)

    # The USD row for the same account must remain unaffected by the JPY diagnostic.
    rows = expected["rows"]
    row = next(row for row in rows if posting_key(row) == ("cash", "JPY"))
    changed_turnover = dict(row, debit=str(int(row["debit"]) + 7), credit=str(int(row["credit"]) + 7))
    changed_rows = [changed_turnover if item is row else item for item in rows]
    check(core, sample, dict(expected, rows=changed_rows), valid=False, errors=["ROW_VALUE:cash:JPY"])

    for changed in ([*rows, row], [item for item in rows if item is not row]):
        check(core, sample, dict(expected, rows=changed), valid=False,
              errors=["ROW_CARDINALITY:cash:JPY"])

    carry = expected["carryForward"]
    changed_amount = dict(carry[0], amount=str(int(carry[0]["amount"]) + 1))
    for changed in ([*carry, carry[0]], carry[1:], [changed_amount, *carry[1:]]):
        check(core, sample, dict(expected, carryForward=changed), valid=False,
              errors=["CARRY_FORWARD_MISMATCH"])
    extra_row = dict(account="unused", unit="JPY", opening="0", debit="0", credit="0", closing="0")
    check(core, sample, dict(expected, rows=[*rows, extra_row]), valid=False, errors=["EXTRA_ROW"])


def verify_input_validation(core, sample, expected):
    for value in ("01", "+1", "-0", "1.0", "1e2", 1):
        invalid = copy.deepcopy(sample)
        invalid["entries"][0]["postings"][0]["amount"] = value
        expect_rejection(core.request("calculate", invalid), "AMOUNT" if isinstance(value, str) else "String expected")

    for field, item, code in (
        ("entries", sample["entries"][0], "DUPLICATE_ENTRY_ID"),
        ("units", dict(id="JPY", scale=2), "UNIT_DEFINITIONS"),
        ("opening", sample["opening"][0], "DUPLICATE_OPENING_KEY"),
    ):
        invalid = {**sample, field: [*sample[field], item]}
        expect_rejection(core.request("calculate", invalid), code)

    invalid = copy.deepcopy(sample)
    posting = invalid["entries"][0]["postings"][0]
    posting["unit"] = "UNKNOWN"
    expect_rejection(core.request("calculate", invalid), "UNKNOWN_UNIT")
    posting["unit"] = "USD"
    expect_rejection(core.request("calculate", invalid), "UNBALANCED_ENTRY")
    expect_rejection(core.request("check", invalid, expected), "UNBALANCED_ENTRY")

    invalid = copy.deepcopy(sample)
    invalid["opening"][0]["unit"] = "UNKNOWN"
    expect_rejection(core.request("calculate", invalid), "UNKNOWN_UNIT")


def verify_posting_budget(core):
    # Opening and both entries count toward one budget, even when all postings share a key.
    posting = dict(account="cash", unit="JPY", amount="0")
    data = dict(
        units=[dict(id="JPY", scale=0)],
        opening=[posting],
        entries=[dict(id="first", postings=[posting] * 9999),
                 dict(id="second", postings=[posting] * 10000)],
    )
    row = dict(account="cash", unit="JPY", opening="0", debit="0", credit="0", closing="0")
    assert calculate(core, data) == dict(rows=[row], carryForward=[])
    data["entries"][1]["postings"].append(posting)
    response = core.request("calculate", data)
    expect_rejection(response, "LIMIT")
    assert response["error"] == "LIMIT: at most 20000 postings including opening", response


def verify_request_limits(core):
    # Reference amounts must also fit the wire representation used for input and checking.
    huge = "9" * 1023
    bounded = dict(units=[dict(id="TOK", scale=6)], opening=[], entries=[
        dict(id=f"large-{n}", postings=[
            dict(account="a", unit="TOK", amount=huge),
            dict(account="b", unit="TOK", amount="-" + huge),
        ]) for n in range(11)
    ])
    expect_rejection(core.request("calculate", bounded), "LIMIT_RESULT")
    expect_rejection(core.request("check", bounded, dict(rows=[], carryForward=[])), "LIMIT_RESULT")

    # Together the original input and full result exceed the smaller calculate envelope.
    limit = 16 * 1024 * 1024
    amount = "9" * 1021
    opening = [
        dict(account=f"account-{n:04d}", unit="USD", amount=amount if n % 2 else "-" + amount)
        for n in range(4100)
    ]
    large = dict(units=[dict(id="USD", scale=2)], opening=opening, entries=[])
    result = calculate(core, large)
    assert len(result["rows"]) == len(opening)
    assert len(json.dumps(dict(input=large, result=result), separators=(",", ":")).encode()) > limit
    check(core, large, result, valid=True)

    # The dispatcher rejects an oversized calculation before validating its fields.
    for operation in ("calculate", "calculateStatements", "calculateRate", "calculateClosing", "calculateRegister",
                      "calculateExpressions", "calculateWorksheet", "calculateEntryTotals", "calculateCostVolumeProfit"):
        payload = json.dumps(dict(protocolVersion=1, operation=operation))
        response = core.submit(payload.ljust(limit + 1))
        assert response["ok"] is False and response["error"] == f"LIMIT: {operation} request exceeds 16 MiB", response

    # Checker requests and unknown operation names still reach their usual validation.
    for operation, code in (("check", "FIELDS"), ("checkStatements", "FIELDS"), ("checkRate", "FIELDS"),
                            ("checkClosing", "FIELDS"), ("unknown", "OPERATION")):
        payload = json.dumps(dict(protocolVersion=1, operation=operation))
        expect_rejection(core.submit(payload.ljust(limit + 1)), code)


def verify_number_limits(core, sample):
    """Lean reads a JSON number in time quadratic in its digits and memory exponential in its exponent, so Core
    bounds each number before reading it."""
    request = json.dumps(dict(protocolVersion=1, operation="calculate", input=sample))

    def submit(version):
        raw = request.replace('"protocolVersion": 1', f'"protocolVersion": {version}', 1)
        assert raw != request
        return core.submit(raw)

    # A number of 1024 characters or with a two-digit exponent is read as usual.
    for version in ("1." + "0" * 1022, "1e+0000", "10e-1"):
        assert submit(version)["ok"] is True, version
    for version in ("1e99", "1e-99", "1e+0099"):
        expect_rejection(submit(version), "PROTOCOL_VERSION")
    # Each case stays harmless if the bound regresses: the harness times out, or `1e100000000` takes 319 MiB.
    for version in ("1." + "0" * 1023, "9" * 4_000_000, "1e100", "1e-100", "1e100000000"):
        expect_rejection(submit(version), "LIMIT")
    # Every number is checked wherever it is, before the request's properties are.
    expect_rejection(core.submit(request[:-1] + ', "x": [{"y": [1, ' + "9" * 1025 + ']}]}'), "LIMIT")


def verify_duplicate_properties(core, sample, expected):
    """A repeated property name is rejected wherever it occurs, including after escape decoding."""
    request = json.dumps(dict(protocolVersion=1, operation="calculate", input=sample))
    posting = json.dumps(sample["opening"][0])
    for raw in (
        request.replace('"operation": "calculate"', '"operation": "check", "operation": "calculate"'),
        request.replace('"protocolVersion": 1', '"protocolVersion": 1, "protocolVersion": 1'),
        request.replace('"units": ', '"units": [], "units": '),
        request.replace(posting, posting[:-1] + ', "amount": "0"}', 1),
        request.replace(posting, posting[:-1] + ', "\\u0061mount": "0"}', 1),
    ):
        assert raw != request
        expect_rejection(core.submit(raw), "DUPLICATE_PROPERTY")
    candidate = json.dumps(dict(protocolVersion=1, operation="check", input=sample, result=expected))
    expect_rejection(core.submit(candidate.replace('"carryForward": ', '"carryForward": [], "carryForward": ')),
                     "DUPLICATE_PROPERTY")
    # The same name in different objects, and "a" beside "A", remain valid.
    assert core.submit(request)["ok"] is True
    rate = dict(protocolVersion=1, operation="calculateRate", input=dict(
        amount="1", sourceScale=0, numerator="1", denominator="1", rounding=dict(mode="floor", scale=0)))
    assert core.submit(json.dumps(rate).replace('"amount": "1"', '"amount": "1", "Amount": "1"'))["error"] \
        .startswith("FIELDS")


def sorted_result(result):
    return {name: sorted(records, key=posting_key) for name, records in result.items()}


def balanced_postings(rng, unit, accounts):
    amounts = [rng.randrange(-10**60, 10**60) for _ in accounts[:-1]]
    amounts.append(-sum(amounts))
    return [dict(account=account, unit=unit, amount=str(amount)) for account, amount in zip(accounts, amounts)]


def verify_generated_books(core):
    rng = random.Random(20261114)
    units = [dict(id="JPY", scale=0), dict(id="USD", scale=2)]
    accounts = ["cash", "bank", "capital", "sales", "expense"]
    for _ in range(40):
        opening = [p for unit in units for p in balanced_postings(rng, unit["id"], ["cash", "capital"])]
        entries = []
        for n in range(rng.randrange(1, 12)):
            unit = rng.choice(units)["id"]
            journal_accounts = rng.choices(accounts, k=rng.randrange(2, 6))
            entries.append(dict(id=f"entry-{n}", postings=balanced_postings(rng, unit, journal_accounts)))

        data = dict(units=units, opening=opening, entries=entries)
        expected = oracle(data)
        check(core, data, expected, valid=True)
        actual = calculate(core, data)
        assert sorted_result(actual) == sorted_result(expected), data

        # An empty next period starts at the carried balances and has zero turnover.
        next_period = dict(units=units, opening=actual["carryForward"], entries=[])
        following = calculate(core, next_period)
        assert sorted_result(following) == sorted_result(oracle(next_period)), next_period


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default=DEFAULT_BINARY)
    core = CoreProcess(parser.parse_args().binary)
    sample = json.loads((ROOT / "examples/calculate.json").read_text())["input"]
    expected = oracle(sample)

    verify_result_comparison(core, sample, expected)
    verify_input_validation(core, sample, expected)
    verify_posting_budget(core)
    verify_request_limits(core)
    verify_number_limits(core, sample)
    verify_duplicate_properties(core, sample, expected)
    verify_generated_books(core)
    print(f"Protocol tests passed: {core.calls} Core calls, independent multi-unit oracle, "
          "40 generated books, round-trip limits and mutations.")


if __name__ == "__main__":
    main()
