#!/usr/bin/env python3
"""Executable protocol tests with an independent Python integer oracle and mutations."""
import argparse
import copy
import json
import random
from collections import defaultdict

from core_process import CoreProcess, DEFAULT_BINARY, ROOT, expect_rejection, expect_verdict


def oracle(data):
    rows = defaultdict(lambda: [0, 0, 0])
    for p in data["opening"]:
        rows[p["account"], p["unit"]][0] += int(p["amount"])
    for entry in data["entries"]:
        for p in entry["postings"]:
            amount = int(p["amount"])
            totals = rows[p["account"], p["unit"]]
            totals[1] += max(amount, 0)
            totals[2] += max(-amount, 0)
    result, carry = [], []
    for (account, unit), (opening, debit, credit) in rows.items():
        closing = opening + debit - credit
        result.append(dict(account=account, unit=unit, opening=str(opening), debit=str(debit),
                           credit=str(credit), closing=str(closing)))
        if closing:
            carry.append(dict(account=account, unit=unit, amount=str(closing)))
    return dict(rows=result, carryForward=carry)


def calculate(core, data):
    response = core.request("calculate", data)
    assert response["ok"] is True, response
    return response["result"]


def check(core, data, result, *, valid):
    expect_verdict(core.request("check", data, result), valid=valid)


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

    changed_turnover = copy.deepcopy(expected)
    row = changed_turnover["rows"][0]
    row["debit"] = str(int(row["debit"]) + 7)
    row["credit"] = str(int(row["credit"]) + 7)
    check(core, sample, changed_turnover, valid=False)

    for name, items in expected.items():
        check(core, sample, {**expected, name: [*items, items[0]]}, valid=False)
        check(core, sample, {**expected, name: items[:-1]}, valid=False)
    extra_row = dict(account="unused", unit="JPY", opening="0", debit="0", credit="0", closing="0")
    check(core, sample, {**expected, "rows": [*expected["rows"], extra_row]}, valid=False)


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


def verify_request_limits(core, sample):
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

    payload = json.dumps(dict(protocolVersion=1, operation="calculate", input=sample))
    response = core.submit(payload.ljust(limit + 1))
    assert response["ok"] is False and response["error"] == "LIMIT: calculate request exceeds 16 MiB", response


def by_key(records):
    return sorted(records, key=lambda record: (record["account"], record["unit"]))


def verify_generated_books(core):
    rng = random.Random(20261114)
    for _ in range(40):
        data = dict(units=[dict(id="JPY", scale=0), dict(id="USD", scale=2)], opening=[], entries=[])
        for n in range(rng.randrange(1, 12)):
            unit = rng.choice(["JPY", "USD"])
            amount = rng.randrange(0, 10**60)
            postings = [
                dict(account=rng.choice(["cash", "bank", "expense"]), unit=unit, amount=str(amount)),
                dict(account=rng.choice(["capital", "sales", "cash"]), unit=unit, amount=str(-amount)),
            ]
            data["entries"].append(dict(id=f"entry-{n}", postings=postings))

        expected = oracle(data)
        check(core, data, expected, valid=True)
        actual = calculate(core, data)
        assert by_key(actual["rows"]) == by_key(expected["rows"]), data

        # An empty next period preserves the carried balances.
        next_period = dict(units=data["units"], opening=actual["carryForward"], entries=[])
        following = calculate(core, next_period)
        assert by_key(following["carryForward"]) == by_key(actual["carryForward"]), data


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default=DEFAULT_BINARY)
    core = CoreProcess(parser.parse_args().binary)
    sample = json.loads((ROOT / "examples/calculate.json").read_text())["input"]
    expected = oracle(sample)

    verify_result_comparison(core, sample, expected)
    verify_input_validation(core, sample, expected)
    verify_posting_budget(core)
    verify_request_limits(core, sample)
    verify_generated_books(core)
    print(f"Protocol tests passed: {core.calls} Core calls, independent multi-unit oracle, "
          "40 generated books, round-trip limits and mutations.")


if __name__ == "__main__":
    main()
