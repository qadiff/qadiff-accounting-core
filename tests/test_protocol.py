#!/usr/bin/env python3
"""Executable protocol tests with an independent Python integer oracle and mutations."""
import argparse
import copy
import json
import random
import subprocess
from collections import defaultdict
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--binary", default=str(Path(__file__).resolve().parents[1] / ".lake/build/bin/accounting-core"))
args = parser.parse_args()
calls = 0


def submit(raw):
    global calls
    completed = subprocess.run([args.binary], input=raw, text=True, capture_output=True,
                               check=True, timeout=30)
    response = json.loads(completed.stdout)
    assert response["protocolVersion"] == 1
    calls += 1
    return response


def call(operation, data, result=None):
    request = dict(protocolVersion=1, operation=operation, input=data)
    if result is not None:
        request["result"] = result
    return submit(json.dumps(request))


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


root = Path(__file__).resolve().parents[1]
sample = json.loads((root / "examples/calculate.json").read_text())["input"]
expected = oracle(sample)
calculated = call("calculate", sample)
assert calculated["ok"]
assert call("check", sample, expected)["valid"]
assert call("check", sample, calculated["result"])["valid"]
permuted = {key: list(reversed(value)) for key, value in expected.items()}
assert call("check", sample, permuted)["valid"]

# Compensating mistakes keep total balance zero; a balance-only checker would miss these.
bad = copy.deepcopy(expected)
bad["rows"][0]["closing"] = str(int(bad["rows"][0]["closing"]) + 1)
bad["rows"][1]["closing"] = str(int(bad["rows"][1]["closing"]) - 1)
assert not call("check", sample, bad)["valid"]
bad = copy.deepcopy(expected)
bad["rows"][0]["debit"] = str(int(bad["rows"][0]["debit"]) + 7)
bad["rows"][0]["credit"] = str(int(bad["rows"][0]["credit"]) + 7)
assert not call("check", sample, bad)["valid"]
for collection in ("rows", "carryForward"):
    bad = copy.deepcopy(expected)
    bad[collection].append(copy.deepcopy(bad[collection][0]))
    assert not call("check", sample, bad)["valid"]
    bad = copy.deepcopy(expected)
    bad[collection].pop()
    assert not call("check", sample, bad)["valid"]
bad = copy.deepcopy(expected)
bad["rows"].append(dict(account="unused", unit="JPY", opening="0", debit="0", credit="0", closing="0"))
assert not call("check", sample, bad)["valid"]

for token in ("01", "+1", "-0", "1.0", "1e2", 1):
    bad = copy.deepcopy(sample)
    bad["entries"][0]["postings"][0]["amount"] = token
    assert not call("calculate", bad)["ok"]
bad = copy.deepcopy(sample)
bad["entries"].append(copy.deepcopy(bad["entries"][0]))
assert "DUPLICATE_ENTRY_ID" in call("calculate", bad)["error"]
bad = copy.deepcopy(sample)
bad["units"].append(dict(id="JPY", scale=2))
assert "UNIT_DEFINITIONS" in call("calculate", bad)["error"]
bad = copy.deepcopy(sample)
bad["opening"].append(copy.deepcopy(bad["opening"][0]))
assert "DUPLICATE_OPENING_KEY" in call("calculate", bad)["error"]
bad = copy.deepcopy(sample)
bad["entries"][0]["postings"][0]["unit"] = "UNKNOWN"
assert "UNKNOWN_UNIT" in call("calculate", bad)["error"]
bad = copy.deepcopy(sample)
bad["entries"][0]["postings"][0]["unit"] = "USD"
assert "UNBALANCED_ENTRY" in call("calculate", bad)["error"]
assert not call("check", bad, expected)["ok"]  # Invalid source input cannot earn a pass.

# The bounded wire must never return amounts its own checker/next opening cannot read.
huge = "9" * 1023
bounded = dict(units=[dict(id="TOK", scale=6)], opening=[], entries=[
    dict(id=f"large-{n}", postings=[dict(account="a", unit="TOK", amount=huge),
                                  dict(account="b", unit="TOK", amount="-" + huge)])
    for n in range(11)])
assert "LIMIT_RESULT" in call("calculate", bounded)["error"]
assert "LIMIT_RESULT" in call("check", bounded, dict(rows=[], carryForward=[]))["error"]

# A supported calculation whose original input and complete result exceed 16 MiB together.
limit = 16 * 1024 * 1024
amount = "9" * 1021
opening = [dict(account=f"account-{n:04d}", unit="USD", amount=amount if n % 2 else "-" + amount)
           for n in range(4100)]
large = dict(units=[dict(id="USD", scale=2)], opening=opening, entries=[])
calculated_large = call("calculate", large)
assert calculated_large["ok"], calculated_large
result = calculated_large["result"]
assert len(result["rows"]) == len(opening)
assert len(json.dumps(dict(input=large, result=result), separators=(",", ":")).encode()) > limit
assert call("check", large, result)["valid"]

# The larger check envelope does not increase the calculate limit.
payload = json.dumps(dict(protocolVersion=1, operation="calculate", input=sample))
oversize = submit(payload.ljust(limit + 1))
assert not oversize["ok"] and oversize["error"] == "LIMIT: calculate request exceeds 16 MiB"

rng = random.Random(20261114)
for run in range(40):
    data = dict(units=[dict(id="JPY", scale=0), dict(id="USD", scale=2)], opening=[], entries=[])
    for n in range(rng.randrange(1, 12)):
        unit = rng.choice(["JPY", "USD"])
        amount = rng.randrange(0, 10**60)
        ps = [dict(account=rng.choice(["cash", "bank", "expense"]), unit=unit, amount=str(amount)),
              dict(account=rng.choice(["capital", "sales", "cash"]), unit=unit, amount=str(-amount))]
        data["entries"].append(dict(id=f"entry-{n}", postings=ps))
    own = oracle(data)
    assert call("check", data, own)["valid"]
    actual = call("calculate", data)
    assert actual["ok"]
    assert sorted(actual["result"]["rows"], key=lambda x: (x["account"], x["unit"])) == sorted(
        own["rows"], key=lambda x: (x["account"], x["unit"]))
    # Closing becomes the exact next opening; an empty next period cannot change it.
    next_period = dict(units=data["units"], opening=actual["result"]["carryForward"], entries=[])
    following = call("calculate", next_period)
    assert following["ok"]
    assert sorted(following["result"]["carryForward"], key=lambda x: (x["account"], x["unit"])) == sorted(
        actual["result"]["carryForward"], key=lambda x: (x["account"], x["unit"]))

print(f"Protocol tests passed: {calls} Core calls, independent multi-unit oracle, 40 generated books, round-trip limits and mutations.")
