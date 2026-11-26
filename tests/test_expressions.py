#!/usr/bin/env python3
"""Compare calculateExpressions with an independent Fraction evaluator and ledger model."""
import argparse
import json
import random
from fractions import Fraction

from core_process import CoreProcess, DEFAULT_BINARY, ROOT, expect_rejection
from test_rates import reference

OPERATORS = {"+": lambda a, b: a + b, "-": lambda a, b: a - b, "*": lambda a, b: a * b, "/": lambda a, b: a / b,
             "max": max, "min": min}


def evaluate(tokens, values):
    stack = []
    for token in tokens:
        if token in OPERATORS:
            right, left = stack.pop(), stack.pop()
            stack.append(OPERATORS[token](left, right))
        else:
            stack.append(Fraction(int(token)) if token.lstrip("-").isdigit() else values[token])
    assert len(stack) == 1
    return stack[0]


def ledger_values(data, reporting, unit, statement):
    """Trial-balance fields computed here from the postings; totals from the published example."""
    rows = {}
    for posting in data["opening"]:
        if posting["unit"] == unit:
            rows.setdefault(posting["account"], [0, 0, 0])[0] += int(posting["amount"])
    for entry in data["entries"]:
        for posting in entry["postings"]:
            if posting["unit"] == unit:
                row = rows.setdefault(posting["account"], [0, 0, 0])
                amount = int(posting["amount"])
                row[1 if amount > 0 else 2] += abs(amount)
    values = {}
    for account, (opening, debit, credit) in rows.items():
        values.update({f"opening:{account}": opening, f"debit:{account}": debit, f"credit:{account}": credit,
                       f"closing:{account}": opening + debit - credit})
    values.update(statement)
    return {name: Fraction(value) for name, value in values.items()}


def request(expressions, ledger=None):
    body = dict(protocolVersion=1, operation="calculateExpressions", expressions=expressions)
    if ledger is not None:
        body["ledger"] = ledger
    return body


def values_of(core, expressions, ledger=None):
    response = core.submit_json(request(expressions, ledger))
    assert response["ok"] is True, response
    return {value["id"]: value for value in response["result"]["values"]}


def expect_fraction(value, expected):
    assert Fraction(int(value["numerator"]), int(value["denominator"])) == expected, (value, expected)
    assert int(value["denominator"]) > 0 and Fraction(int(value["numerator"]), int(value["denominator"])).denominator == \
        int(value["denominator"]), ("not in lowest terms", value)


def random_expression(rng, names):
    """A random well-formed postfix expression over literals and names, avoiding division by zero."""
    tokens, depth = [], 0
    for _ in range(rng.randint(1, 12)):
        if depth >= 2 and rng.random() < 0.5:
            tokens.append(rng.choice(["+", "-", "*", "/", "max", "min"]))
            depth -= 1
        else:
            tokens.append(rng.choice(names) if names and rng.random() < 0.4 else str(rng.randint(-10 ** 6, 10 ** 6)))
            depth += 1
    tokens += ["+"] * (depth - 1)
    return tokens


def verify_ledger_values(core):
    example = json.loads((ROOT / "examples/calculate-statements.json").read_text(encoding="utf-8"))
    ledger = dict(input=example["input"], reporting=example["reporting"], unit="JPY")
    # Totals of the published JPY example (docs/README.ja.md).
    statement = dict(netIncome=160, assets=2100, liabilities=440, totalEquity=1660, openingCash=1300, operating=150,
                     investing=-220, financing=350, netChange=280, cash=1580)
    values = ledger_values(example["input"], example["reporting"], "JPY", statement)
    names = sorted(values)
    expressions = [dict(id=f"n{index}", tokens=[name]) for index, name in enumerate(names)]
    expressions += [dict(id="balance", tokens=["assets", "liabilities", "-", "totalEquity", "-"]),
                    dict(id="cash", tokens=["openingCash", "netChange", "+", "cash", "-"])]
    result = values_of(core, expressions, ledger)
    for index, name in enumerate(names):
        expect_fraction(result[f"n{index}"], values[name])
    expect_fraction(result["balance"], Fraction(0))
    expect_fraction(result["cash"], Fraction(0))
    clamp = values_of(core, [dict(id="up", tokens=["-3", "0", "max"]), dict(id="down", tokens=["1", "3", "/", "-1", "min"]),
                             dict(id="loss", tokens=["0", "netIncome", "-", "0", "max"])], ledger)
    expect_fraction(clamp["up"], Fraction(0))
    expect_fraction(clamp["down"], Fraction(-1))
    expect_fraction(clamp["loss"], Fraction(0))
    rng = random.Random(20261125)
    generated = [dict(id=f"r{index}", tokens=random_expression(rng, names)) for index in range(300)]
    exact = {}
    for expression in generated:
        try:
            exact[expression["id"]] = evaluate(expression["tokens"], values)
        except ZeroDivisionError:
            exact[expression["id"]] = None
    safe = [expression for expression in generated if exact[expression["id"]] is not None]
    result = values_of(core, safe, ledger)
    for expression in safe:
        expect_fraction(result[expression["id"]], exact[expression["id"]])
    expect_rejection(core.submit_json(request([dict(id="u", tokens=["closing:missing"])], ledger)), "UNKNOWN_VALUE")
    expect_rejection(core.submit_json(request([dict(id="u", tokens=["netIncome"])], dict(ledger, unit="EUR"))),
                     "EXPRESSION_UNIT")
    unbalanced = json.loads(json.dumps(ledger))
    unbalanced["input"]["entries"][0]["postings"][0]["amount"] = "1"
    expect_rejection(core.submit_json(request([dict(id="u", tokens=["1"])], unbalanced)), "UNBALANCED_ENTRY")


def verify_rounding(core):
    rng = random.Random(7)
    modes = ["floor", "ceiling", "towardZero", "awayFromZero", "halfAwayFromZero"]
    cases = []
    for index in range(150):
        numerator, denominator = rng.randint(-10 ** 9, 10 ** 9), rng.randint(1, 10 ** 6)
        cases.append(dict(id=f"q{index}", tokens=[str(numerator), str(denominator), "/"],
                          rounding=dict(mode=modes[index % 5], scale=rng.choice([0, 2, 4, 18]))))
    cases.append(dict(id="tie", tokens=["-125", "100", "/"], rounding=dict(mode="halfAwayFromZero", scale=1)))
    result = values_of(core, cases)
    for case in cases:
        numerator, denominator = (int(token) for token in case["tokens"][:2])
        model = reference(dict(amount=str(numerator), sourceScale=0, numerator="1", denominator=str(denominator),
                               rounding=case["rounding"]))
        assert (result[case["id"]]["amount"], result[case["id"]]["scale"]) == (model["amount"], model["scale"]), case
    assert result["tie"]["amount"] == "-13"


def verify_rejections(core):
    for tokens, code in ((["1", "0", "/"], "DIVISION_BY_ZERO"), (["1", "+"], "EXPRESSION_STACK"),
                         (["1", "2"], "EXPRESSION_STACK"), ([], "EXPRESSION_STACK"), (["netIncome"], "UNKNOWN_VALUE"),
                         (["+5"], "EXPRESSION_NUMBER"), (["05"], "EXPRESSION_NUMBER"), (["-0"], "EXPRESSION_NUMBER"),
                         (["9" * 1025], "EXPRESSION_NUMBER"), ([""], "EXPRESSION_VALUE"), (["x" * 257], "EXPRESSION_VALUE")):
        response = core.submit_json(request([dict(id="bad", tokens=tokens)]))
        expect_rejection(response, code)
        if code in ("DIVISION_BY_ZERO", "EXPRESSION_STACK", "UNKNOWN_VALUE"):
            assert response["error"].split(":")[1] == "bad", response
    expect_rejection(core.submit_json(request([dict(id="a", tokens=["1"]), dict(id="a", tokens=["2"])])),
                     "DUPLICATE_EXPRESSION_ID")
    expect_rejection(core.submit_json(request([dict(id="a", tokens=["1"], extra=1)])), "FIELDS")
    expect_rejection(core.submit_json(request([dict(id="a", tokens=["1"])] * 2001)), "LIMIT")
    expect_rejection(core.submit_json(request([dict(id="a", tokens=["1"] + ["1", "+"] * 128)])), "LIMIT")
    huge = ["9" * 64] * 17 + ["*"] * 16
    expect_rejection(core.submit_json(request([dict(id="a", tokens=huge)])), "LIMIT_RESULT")


def verify_literal_limits(core):
    """Literals share the 1024-character amount limit, so any amount Core returns can be passed back."""
    longest, negative = "9" * 1024, "-" + "9" * 1023
    values = values_of(core, [dict(id="long", tokens=[longest]), dict(id="negative", tokens=[negative]),
                              dict(id="sum", tokens=["9" * 100, "1", "+"])])
    expect_fraction(values["long"], Fraction(int(longest)))
    expect_fraction(values["negative"], Fraction(int(negative)))
    expect_fraction(values["sum"], Fraction(10 ** 100))
    # The length is checked before the conversion, whose time grows with the square of the digits: converting the
    # last token first would exceed the 30-second timeout.
    for token in ("9" * 1025, "-" + "9" * 1024, "9" * 4_000_000):
        expect_rejection(core.submit_json(request([dict(id="bad", tokens=[token])])), "EXPRESSION_NUMBER")


def verify_error_ids(core):
    """Parse and result-size errors name the expression at fault."""
    for tokens, code in ((["+5"], "EXPRESSION_NUMBER"), ([""], "EXPRESSION_VALUE"),
                         (["1"] + ["1", "+"] * 128, "LIMIT"), (["9" * 64] * 17 + ["*"] * 16, "LIMIT_RESULT")):
        response = core.submit_json(request([dict(id="ok", tokens=["1"]), dict(id="bad", tokens=tokens)]))
        expect_rejection(response, code)
        assert response["error"].split(":")[1] == "bad", response


def verify_ledger_limit(core):
    """The statements behind an expression ledger pass the amount limit, as in calculateStatements, although the
    response shows only expression values: two assets of 9 * 10^1023 total 1025 characters while every row fits."""
    posting = lambda account, amount: dict(account=account, unit="JPY", amount=amount)
    postings = [posting(f"a{i}", "9" + "0" * 1023) for i in range(2)] + \
        [posting(f"l{i}", "-9" + "0" * 1022) for i in range(20)]
    data = dict(units=[dict(id="JPY", scale=0)], opening=[], entries=[dict(id="e", postings=postings)])
    reporting = dict(accounts=[dict(account=p["account"], kind="asset" if p["account"][0] == "a" else "liability")
                               for p in postings], cashAllocations=[])
    assert core.request("calculate", data)["ok"] is True
    ledger = dict(input=data, reporting=reporting, unit="JPY")
    expect_rejection(core.submit_json(request([dict(id="one", tokens=["1"])], ledger)), "LIMIT_RESULT")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default=DEFAULT_BINARY)
    core = CoreProcess(parser.parse_args().binary)
    verify_ledger_values(core)
    verify_rounding(core)
    verify_rejections(core)
    verify_literal_limits(core)
    verify_error_ids(core)
    verify_ledger_limit(core)
    print(f"Expression tests passed with {core.calls} Core calls.")


if __name__ == "__main__":
    main()
