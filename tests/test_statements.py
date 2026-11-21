#!/usr/bin/env python3
"""Exercise statement calculation and checking against independently worked totals."""
import argparse
import copy
import json

from core_process import CoreProcess, DEFAULT_BINARY, ROOT


def section(lines, total):
    return dict(lines=[dict(account=account, amount=str(amount)) for account, amount in lines],
                total=str(total))


def expected_statements():
    jpy = dict(
        unit="JPY",
        profitAndLoss=dict(revenue=section([("sales", 250)], 250),
                           expenses=section([("wages", 90)], 90), netIncome="160"),
        balanceSheet=dict(
            assets=section([("bank", 200), ("cash", 1380), ("equipment", 220),
                            ("receivables", 300), ("retired-equipment", 0)], 2100),
            liabilities=section([("loan", 350), ("payroll-payable", 90)], 440),
            equity=section([("capital", 1200)], 1200),
            openingUnclosedIncome="300", periodNetIncome="160", totalEquity="1660",
            cashAndEquivalents="1580",
        ),
        cashFlow=dict(openingCash="1300", operating="150", investing="-220", financing="350",
                      netChange="280", closingCash="1580"),
    )
    usd = dict(
        unit="USD",
        profitAndLoss=dict(revenue=section([("sales", -9)], -9),
                           expenses=section([("wages", 20)], 20), netIncome="-29"),
        balanceSheet=dict(
            assets=section([("cash", 51)], 51), liabilities=section([], 0),
            equity=section([("capital", 80)], 80),
            openingUnclosedIncome="0", periodNetIncome="-29", totalEquity="51",
            cashAndEquivalents="51",
        ),
        cashFlow=dict(openingCash="0", operating="-29", investing="0", financing="80",
                      netChange="51", closingCash="51"),
    )
    empty = dict(
        unit="EMPTY",
        profitAndLoss=dict(revenue=section([], 0), expenses=section([], 0), netIncome="0"),
        balanceSheet=dict(
            assets=section([], 0), liabilities=section([], 0), equity=section([], 0),
            openingUnclosedIncome="0", periodNetIncome="0", totalEquity="0",
            cashAndEquivalents="0",
        ),
        cashFlow=dict(openingCash="0", operating="0", investing="0", financing="0",
                      netChange="0", closingCash="0"),
    )
    return dict(statements=[jpy, usd, empty])


def by_key(result):
    result = copy.deepcopy(result)
    result["statements"].sort(key=lambda statement: statement["unit"])
    for statement in result["statements"]:
        for report in (statement["profitAndLoss"], statement["balanceSheet"]):
            for value in report.values():
                if isinstance(value, dict):
                    value["lines"].sort(key=lambda line: line["account"])
    return result


def submit(core, request):
    return core.submit(json.dumps(request))


def calculate(core, request, expected):
    response = submit(core, request)
    assert response["ok"] is True, response
    assert by_key(response["result"]) == by_key(expected), response
    return response["result"]


def check(core, request, result, *, valid):
    response = submit(core, dict(request, operation="checkStatements", result=result))
    assert response["ok"] is True and response["valid"] is valid, response


def reject(core, request):
    response = submit(core, request)
    assert response["ok"] is False and isinstance(response["error"], str), response


def at(value, path):
    for key in path:
        value = value[key]
    return value


def replace(value, path, new):
    value = copy.deepcopy(value)
    at(value, path[:-1])[path[-1]] = new
    return value


def verify_calculation(core, request, expected):
    actual = calculate(core, request, expected)
    check(core, request, actual, valid=True)
    check(core, request, expected, valid=True)

    def reverse_arrays(value):
        if isinstance(value, list):
            return [reverse_arrays(item) for item in reversed(value)]
        if isinstance(value, dict):
            return {key: reverse_arrays(item) for key, item in value.items()}
        return value

    check(core, request, reverse_arrays(expected), valid=True)
    reordered = copy.deepcopy(request)
    for field in ("units", "opening", "entries"):
        reordered["input"][field].reverse()
    reordered["reporting"] = reverse_arrays(reordered["reporting"])
    calculate(core, reordered, expected)

    # A transfer can share its cash postings with classified external cash flows.
    mixed = copy.deepcopy(request)
    allocations = mixed["reporting"]["cashAllocations"]
    allocations[2]["parts"] = [dict(activity="transfer", amount="-100"),
                               dict(activity="operating", amount="-20")]
    allocations[3]["parts"] = [dict(activity="transfer", amount="100"),
                               dict(activity="financing", amount="20")]
    mixed_expected = copy.deepcopy(expected)
    mixed_expected["statements"][0]["cashFlow"].update(operating="130", financing="370")
    calculate(core, mixed, mixed_expected)


def verify_next_period(core, request, expected):
    baseline = core.request("calculate", request["input"])
    assert baseline["ok"] is True, baseline
    next_request = dict(
        request,
        input=dict(units=request["input"]["units"], opening=baseline["result"]["carryForward"],
                   entries=[]),
        reporting=dict(accounts=request["reporting"]["accounts"], cashAllocations=[]),
    )
    following = copy.deepcopy(expected)
    jpy, usd, _empty = following["statements"]
    jpy["profitAndLoss"] = dict(revenue=section([("sales", 0)], 0),
                                expenses=section([("wages", 0)], 0), netIncome="0")
    jpy["balanceSheet"]["assets"] = section(
        [("bank", 200), ("cash", 1380), ("equipment", 220), ("receivables", 300)], 2100)
    jpy["balanceSheet"].update(openingUnclosedIncome="460", periodNetIncome="0")
    jpy["cashFlow"] = dict(openingCash="1580", operating="0", investing="0", financing="0",
                          netChange="0", closingCash="1580")
    usd["profitAndLoss"] = copy.deepcopy(jpy["profitAndLoss"])
    usd["balanceSheet"].update(openingUnclosedIncome="-29", periodNetIncome="0")
    usd["cashFlow"] = dict(openingCash="51", operating="0", investing="0", financing="0",
                          netChange="0", closingCash="51")
    calculate(core, next_request, following)
    check(core, next_request, following, valid=True)


def verify_depreciation(core, request, expected):
    # Depreciation records an expense and a contra-asset, with no cash movement.
    adjusted = copy.deepcopy(request)
    adjusted["input"]["entries"].append(dict(id="depreciation", postings=[
        dict(account="depreciation", unit="JPY", amount="30"),
        dict(account="accumulated-depreciation", unit="JPY", amount="-30"),
    ]))
    adjusted["reporting"]["accounts"].extend([
        dict(account="depreciation", kind="expense"),
        dict(account="accumulated-depreciation", kind="asset"),
    ])
    after = copy.deepcopy(expected)
    jpy = after["statements"][0]
    jpy["profitAndLoss"].update(expenses=section([("wages", 90), ("depreciation", 30)], 120),
                               netIncome="130")
    assets = jpy["balanceSheet"]["assets"]
    assets["lines"].append(dict(account="accumulated-depreciation", amount="-30"))
    assets["total"] = "2070"
    jpy["balanceSheet"].update(periodNetIncome="130", totalEquity="1630")
    calculate(core, adjusted, after)
    check(core, adjusted, after, valid=True)


def verify_mismatches(core, request, expected):
    jpy = ("statements", 0)
    assets_path = (*jpy, "balanceSheet", "assets", "lines")
    assets = at(expected, assets_path)
    mutations = (
        ((*jpy, "profitAndLoss", "revenue", "total"), "251"),
        ((*jpy, "profitAndLoss", "netIncome"), "161"),
        ((*jpy, "balanceSheet", "openingUnclosedIncome"), "301"),
        ((*jpy, "balanceSheet", "periodNetIncome"), "159"),
        ((*jpy, "balanceSheet", "totalEquity"), "1659"),
        ((*jpy, "balanceSheet", "cashAndEquivalents"), "1581"),
        ((*jpy, "cashFlow", "netChange"), "279"),
        ((*jpy, "cashFlow", "closingCash"), "1579"),
        (assets_path, assets[:-1]),
        (assets_path, [*assets, assets[-1]]),
        (assets_path, [*assets, dict(account="unused", amount="0")]),
        (("statements",), expected["statements"][:-1]),
        (("statements",), [*expected["statements"], expected["statements"][-1]]),
        (("statements", 2, "unit"), "UNKNOWN"),
    )
    for path, new in mutations:
        check(core, request, replace(expected, path, new), valid=False)

    # Matching totals cannot conceal compensating errors in individual lines or activities.
    compensated = copy.deepcopy(expected)
    lines = at(compensated, assets_path)
    lines[0]["amount"], lines[1]["amount"] = "201", "1379"
    check(core, request, compensated, valid=False)
    compensated = copy.deepcopy(expected)
    compensated["statements"][0]["cashFlow"].update(operating="149", investing="-219")
    check(core, request, compensated, valid=False)


def verify_reporting_validation(core, request, expected):
    accounts_path = ("reporting", "accounts")
    allocations_path = ("reporting", "cashAllocations")
    accounts, allocations = at(request, accounts_path), at(request, allocations_path)
    combined = (*allocations_path, 0)
    parts = (*combined, "parts")
    mutations = (
        (accounts_path, [account for account in accounts if account["account"] != "retired-equipment"]),
        (accounts_path, [*accounts, accounts[0]]),
        ((*accounts_path, 0, "kind"), "income"),
        (allocations_path, allocations[1:]),
        (allocations_path, [*allocations, allocations[0]]),
        (allocations_path, [*allocations, dict(entryId="zero-postings", postingIndex=1,
                                             parts=[dict(activity="operating", amount="0")])]),
        ((*combined, "entryId"), "unknown-entry"),
        ((*combined, "postingIndex"), 0),
        ((*combined, "postingIndex"), 3),
        ((*combined, "postingIndex"), 1.5),
        ((*combined, "postingIndex"), -1),
        ((*combined, "postingIndex"), 20000),
        ((*combined, "postingIndex"), True),
        (parts, []),
        (parts, [dict(activity="operating", amount="100")] * 5),
        (parts, [dict(activity="operating", amount="150"), dict(activity="operating", amount="350")]),
        (parts, [dict(activity="operating", amount="501"), dict(activity="financing", amount="-1")]),
        (parts, [dict(activity="operating", amount="500"), dict(activity="financing", amount="0")]),
        (parts, [dict(activity="operating", amount="499")]),
        ((*parts, 0, "activity"), "income"),
        ((*parts, 0, "amount"), "0150"),
        ((*parts, 0, "amount"), 150),
        ((*allocations_path, 2, "parts", 0, "activity"), "operating"),
    )
    for path, value in mutations:
        invalid = replace(request, path, value)
        reject(core, invalid)
        reject(core, dict(invalid, operation="checkStatements", result=expected))

    raw = json.dumps(request)
    for spelling in ("1.0", "10e-1"):
        reformatted = raw.replace('"postingIndex": 1', f'"postingIndex": {spelling}', 1)
        response = core.submit(reformatted)
        assert response["ok"] is True and by_key(response["result"]) == by_key(expected), response
    fractional = raw.replace('"postingIndex": 1', '"postingIndex": 1.0000000000000001', 1)
    assert core.submit(fractional)["ok"] is False


def verify_transfer_validation(core, request):
    # Both entries balance independently and transfer parts cancel only across entry IDs.
    def postings(unit, amount):
        return [dict(account="cash", unit=unit, amount=str(amount)),
                dict(account="capital", unit=unit, amount=str(-amount))]

    def allocation(entry_id, index, amount):
        return dict(entryId=entry_id, postingIndex=index,
                    parts=[dict(activity="transfer", amount=str(amount))])

    units = request["input"]["units"]
    other_entries = [dict(id="incoming", postings=postings("JPY", 10)),
                     dict(id="outgoing", postings=postings("JPY", -10))]
    other_allocations = [allocation("incoming", 0, 10), allocation("outgoing", 0, -10)]
    reject(core, dict(request, input=dict(units=units, opening=[], entries=other_entries),
                      reporting=dict(request["reporting"], cashAllocations=other_allocations)))

    # An entry may contain several units, but transfer parts must cancel in each one.
    mixed_entries = [dict(id="mixed", postings=postings("JPY", 10) + postings("USD", -10))]
    mixed_allocations = [allocation("mixed", 0, 10), allocation("mixed", 2, -10)]
    reject(core, dict(request, input=dict(units=units, opening=[], entries=mixed_entries),
                      reporting=dict(request["reporting"], cashAllocations=mixed_allocations)))


def verify_shapes_and_limits(core, request, expected):
    check_request = dict(request, operation="checkStatements", result=expected)
    for envelope, paths in (
        (request, [(), ("input",), ("reporting",), ("reporting", "accounts", 0),
                   ("reporting", "cashAllocations", 0), ("reporting", "cashAllocations", 0, "parts", 0)]),
        (check_request, [("result",), ("result", "statements", 0),
                         ("result", "statements", 0, "profitAndLoss"),
                         ("result", "statements", 0, "profitAndLoss", "revenue"),
                         ("result", "statements", 0, "profitAndLoss", "revenue", "lines", 0),
                         ("result", "statements", 0, "balanceSheet"),
                         ("result", "statements", 0, "cashFlow")]),
    ):
        for path in paths:
            excessive = copy.deepcopy(envelope)
            at(excessive, path)["unexpected"] = "0"
            reject(core, excessive)
            incomplete = copy.deepcopy(envelope)
            target = at(incomplete, path)
            del target[next(iter(target))]
            reject(core, incomplete)

    reject(core, dict(request, result=expected))
    reject(core, dict(request, operation="checkStatements"))
    reject(core, replace(check_request, ("result", "statements", 0, "cashFlow", "operating"), "-0"))
    reject(core, replace(check_request, ("result", "statements", 0, "cashFlow", "operating"), "1" * 1025))

    unbalanced = replace(request, ("input", "entries", 0, "postings", 1, "unit"), "USD")
    reject(core, unbalanced)
    reject(core, dict(unbalanced, operation="checkStatements", result=expected))

    # Each section fits independently, but the candidate has a combined line budget.
    candidate = copy.deepcopy(expected)
    for statement in candidate["statements"]:
        for report in (statement["profitAndLoss"], statement["balanceSheet"]):
            for value in report.values():
                if isinstance(value, dict):
                    value["lines"] = []
    balance_sheet = candidate["statements"][0]["balanceSheet"]
    balance_sheet["assets"]["lines"] = [dict(account="cash", amount="0")] * 10000
    balance_sheet["liabilities"]["lines"] = [dict(account="loan", amount="0")] * 10000
    check(core, request, candidate, valid=False)
    balance_sheet["liabilities"]["lines"].append(dict(account="payroll-payable", amount="0"))
    reject(core, dict(request, operation="checkStatements", result=candidate))

    # Individually bounded lines can produce a section total outside the wire amount limit.
    amount = "9" * 1023
    opening, accounts = [], []
    for index in range(11):
        asset = f"asset-{index}"
        capital = f"capital-{index}"
        opening.extend([dict(account=asset, unit="JPY", amount=amount),
                        dict(account=capital, unit="JPY", amount="-" + amount)])
        accounts.extend([dict(account=asset, kind="asset"), dict(account=capital, kind="equity")])
    oversized = dict(request, input=dict(units=request["input"]["units"], opening=opening, entries=[]),
                     reporting=dict(accounts=accounts, cashAllocations=[]))
    reject(core, oversized)
    reject(core, dict(oversized, operation="checkStatements", result=expected))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default=DEFAULT_BINARY)
    core = CoreProcess(parser.parse_args().binary)
    request = json.loads((ROOT / "examples/calculate-statements.json").read_text(encoding="utf-8"))
    expected = expected_statements()

    verify_calculation(core, request, expected)
    verify_next_period(core, request, expected)
    verify_depreciation(core, request, expected)
    verify_mismatches(core, request, expected)
    verify_reporting_validation(core, request, expected)
    verify_transfer_validation(core, request)
    verify_shapes_and_limits(core, request, expected)
    print(f"Statement tests passed with {core.calls} Core calls.")


if __name__ == "__main__":
    main()
