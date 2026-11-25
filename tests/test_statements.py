#!/usr/bin/env python3
"""Exercise statement calculation and checking against independently worked totals."""
import argparse
import copy
import json

from core_process import CoreProcess, DEFAULT_BINARY, ROOT, expect_rejection, expect_verdict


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


def sections(statement):
    pl = statement["profitAndLoss"]
    bs = statement["balanceSheet"]
    return pl["revenue"], pl["expenses"], bs["assets"], bs["liabilities"], bs["equity"]


def by_key(result):
    result = copy.deepcopy(result)
    result["statements"].sort(key=lambda statement: statement["unit"])
    for statement in result["statements"]:
        for item in sections(statement):
            item["lines"].sort(key=lambda line: line["account"])
    return result


def calculate(core, request, expected):
    response = core.submit_json(request)
    assert response["ok"] is True, response
    assert by_key(response["result"]) == by_key(expected), response
    return response["result"]


def check_request(request, result):
    return dict(request, operation="checkStatements", result=result)


def check(core, request, result, *, valid, errors=None):
    expect_verdict(core.submit_json(check_request(request, result)), valid=valid, errors=errors)


def reject(core, request, code):
    expect_rejection(core.submit_json(request), code)


def reject_in_both_modes(core, request, result, code):
    for envelope in (request, check_request(request, result)):
        reject(core, envelope, code)


def at(value, path):
    for key in path:
        value = value[key]
    return value


def replace(value, path, new):
    value = copy.deepcopy(value)
    at(value, path[:-1])[path[-1]] = new
    return value


def allocation_index(allocations, entry_id, posting_index):
    return next(
        index for index, allocation in enumerate(allocations)
        if (allocation["entryId"], allocation["postingIndex"]) == (entry_id, posting_index)
    )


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
    outgoing = allocation_index(allocations, "internal-transfer", 0)
    incoming = allocation_index(allocations, "internal-transfer", 1)
    allocations[outgoing]["parts"] = [dict(activity="transfer", amount="-100"),
                                      dict(activity="operating", amount="-20")]
    allocations[incoming]["parts"] = [dict(activity="transfer", amount="100"),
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
    pl = ("PROFIT_AND_LOSS_MISMATCH:JPY",)
    bs = ("BALANCE_SHEET_MISMATCH:JPY",)
    cf = ("CASH_FLOW_MISMATCH:JPY",)
    missing_unit = ("STATEMENT_UNIT_CARDINALITY:EMPTY",)
    mutations = (
        ((*jpy, "profitAndLoss", "revenue", "total"), "251", pl),
        ((*jpy, "profitAndLoss", "netIncome"), "161", pl),
        ((*jpy, "balanceSheet", "openingUnclosedIncome"), "301", bs),
        ((*jpy, "balanceSheet", "periodNetIncome"), "159", bs),
        ((*jpy, "balanceSheet", "totalEquity"), "1659", bs),
        ((*jpy, "balanceSheet", "cashAndEquivalents"), "1581", bs),
        ((*jpy, "cashFlow", "netChange"), "279", cf),
        ((*jpy, "cashFlow", "closingCash"), "1579", cf),
        (assets_path, assets[:-1], bs),
        (assets_path, [*assets, assets[-1]], bs),
        (assets_path, [*assets, dict(account="unused", amount="0")], bs),
        (("statements",), expected["statements"][:-1], missing_unit),
        (("statements",), [*expected["statements"], expected["statements"][-1]], missing_unit),
        (("statements", 2, "unit"), "UNKNOWN", (*missing_unit, "EXTRA_STATEMENT_UNIT")),
    )
    for path, new, errors in mutations:
        check(core, request, replace(expected, path, new), valid=False, errors=errors)

    # Matching totals cannot conceal compensating errors in individual lines or activities.
    compensated = copy.deepcopy(expected)
    lines = at(compensated, assets_path)
    lines[0]["amount"], lines[1]["amount"] = "201", "1379"
    check(core, request, compensated, valid=False, errors=bs)
    compensated = copy.deepcopy(expected)
    compensated["statements"][0]["cashFlow"].update(operating="149", investing="-219")
    check(core, request, compensated, valid=False, errors=cf)


def verify_reporting_validation(core, request, expected):
    accounts_path = ("reporting", "accounts")
    allocations_path = ("reporting", "cashAllocations")
    accounts, allocations = at(request, accounts_path), at(request, allocations_path)
    combined_index = allocation_index(allocations, "combined-deposit", 1)
    combined = allocations[combined_index]
    combined_path = (*allocations_path, combined_index)
    parts = (*combined_path, "parts")
    transfer = allocation_index(allocations, "internal-transfer", 0)
    zero_cash = dict(entryId="zero-postings", postingIndex=1,
                     parts=[dict(activity="operating", amount="1")])
    # Extra references leave all real allocations in place, exercising reference validation
    # independently of the missing-allocation rule.
    mutations = (
        (accounts_path, [a for a in accounts if a["account"] != "retired-equipment"], "MISSING_ACCOUNT_CLASSIFICATION"),
        (accounts_path, [*accounts, accounts[0]], "DUPLICATE_ACCOUNT_CLASSIFICATION"),
        ((*accounts_path, 0, "kind"), "income", "ACCOUNT_KIND"),
        (allocations_path, [a for a in allocations if a is not combined], "MISSING_CASH_ALLOCATION"),
        (allocations_path, [*allocations, combined], "DUPLICATE_CASH_ALLOCATION"),
        (allocations_path, [*allocations, zero_cash], "CASH_ALLOCATION_NOT_CASH"),
        (allocations_path, [*allocations, dict(combined, postingIndex=0)], "CASH_ALLOCATION_NOT_CASH"),
        (allocations_path, [*allocations, dict(combined, entryId="unknown-entry")], "UNKNOWN_CASH_POSTING"),
        (allocations_path, [*allocations, dict(combined, postingIndex=3)], "UNKNOWN_CASH_POSTING"),
        (parts, [], "CASH_ALLOCATION_PARTS"),
        (parts, [dict(activity="operating", amount="100")] * 5, "LIMIT"),
        (parts, [dict(activity="operating", amount="150"), dict(activity="operating", amount="350")],
         "DUPLICATE_CASH_ACTIVITY"),
        (parts, [dict(activity="operating", amount="501"), dict(activity="financing", amount="-1")],
         "CASH_ALLOCATION_SIGN"),
        (parts, [dict(activity="operating", amount="500"), dict(activity="financing", amount="0")],
         "CASH_ALLOCATION_SIGN"),
        (parts, [dict(activity="operating", amount="499")], "CASH_ALLOCATION_AMOUNT_MISMATCH"),
        ((*parts, 0, "activity"), "income", "CASH_ACTIVITY"),
        ((*parts, 0, "amount"), "0150", "AMOUNT"),
        ((*parts, 0, "amount"), 150, "String expected"),
        ((*allocations_path, transfer, "parts", 0, "activity"), "operating", "CASH_TRANSFER_UNBALANCED"),
    )
    for path, value, code in mutations:
        reject_in_both_modes(core, replace(request, path, value), expected, code)
    for value in (1.5, -1, 20000, True):
        invalid = replace(request, (*combined_path, "postingIndex"), value)
        reject_in_both_modes(core, invalid, expected, "POSTING_INDEX")

    raw = json.dumps(request)
    for spelling, is_integer in (("1.0", True), ("10e-1", True), ("1.0000000000000001", False)):
        reformatted = raw.replace('"postingIndex": 1', f'"postingIndex": {spelling}', 1)
        assert reformatted != raw
        response = core.submit(reformatted)
        if is_integer:
            assert response["ok"] is True and by_key(response["result"]) == by_key(expected), response
        else:
            expect_rejection(response, "POSTING_INDEX")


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
                      reporting=dict(request["reporting"], cashAllocations=other_allocations)),
           "CASH_TRANSFER_UNBALANCED")

    # An entry may contain several units, but transfer parts must cancel in each one. The error names the
    # first unbalanced unit in posting order.
    def unbalanced(entry_postings, transfers):
        entries = [dict(id="mixed", postings=entry_postings)]
        allocations = [allocation("mixed", index, amount) for index, amount in transfers]
        response = core.submit_json(dict(request, input=dict(units=units, opening=[], entries=entries),
                                         reporting=dict(request["reporting"], cashAllocations=allocations)))
        expect_rejection(response, "CASH_TRANSFER_UNBALANCED")
        return response["error"]

    assert unbalanced(postings("JPY", 10) + postings("USD", -10), [(0, 10), (2, -10)]) == \
        "CASH_TRANSFER_UNBALANCED:mixed:JPY"
    assert unbalanced(postings("JPY", 10) + postings("JPY", -10) + postings("USD", 5),
                      [(0, 10), (2, -10), (4, 5)]) == "CASH_TRANSFER_UNBALANCED:mixed:USD"


def verify_shapes(core, request, expected):
    candidate = check_request(request, expected)
    unit = ("result", "statements", 0)
    revenue = (*unit, "profitAndLoss", "revenue")
    for envelope, fields in (
        (request, [
            ((), "input"),
            (("input",), "opening"),
            (("reporting",), "cashAllocations"),
            (("reporting", "accounts", 0), "kind"),
            (("reporting", "cashAllocations", 0), "postingIndex"),
            (("reporting", "cashAllocations", 0, "parts", 0), "activity"),
        ]),
        (candidate, [
            (("result",), "statements"),
            (unit, "unit"),
            ((*unit, "profitAndLoss"), "netIncome"),
            (revenue, "total"),
            ((*revenue, "lines", 0), "account"),
            ((*unit, "balanceSheet"), "periodNetIncome"),
            ((*unit, "cashFlow"), "closingCash"),
        ]),
    ):
        for path, field in fields:
            excessive = copy.deepcopy(envelope)
            at(excessive, path)["unexpected"] = "0"
            reject(core, excessive, "FIELDS")
            incomplete = copy.deepcopy(envelope)
            del at(incomplete, path)[field]
            reject(core, incomplete, "FIELDS")

    reject(core, dict(request, result=expected), "FIELDS")
    reject(core, dict(request, operation="checkStatements"), "FIELDS")
    unbalanced = replace(request, ("input", "entries", 0, "postings", 1, "unit"), "USD")
    reject_in_both_modes(core, unbalanced, expected, "UNBALANCED_ENTRY")


def verify_limits(core, request, expected):
    statement_request = check_request(request, expected)
    amount_path = ("result", "statements", 0, "cashFlow", "operating")
    reject(core, replace(statement_request, amount_path, "-0"), "AMOUNT")
    reject(core, replace(statement_request, amount_path, "1" * 1025), "AMOUNT")

    # Each section fits independently, but the candidate has a combined line budget.
    candidate = copy.deepcopy(expected)
    for statement in candidate["statements"]:
        for item in sections(statement):
            item["lines"] = []
    balance_sheet = candidate["statements"][0]["balanceSheet"]
    balance_sheet["assets"]["lines"] = [dict(account="cash", amount="0")] * 10000
    balance_sheet["liabilities"]["lines"] = [dict(account="loan", amount="0")] * 10000
    check(core, request, candidate, valid=False)
    balance_sheet["liabilities"]["lines"].append(dict(account="payroll-payable", amount="0"))
    reject(core, check_request(request, candidate), "LIMIT")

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
    reject_in_both_modes(core, oversized, expected, "LIMIT_RESULT")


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
    verify_shapes(core, request, expected)
    verify_limits(core, request, expected)
    print(f"Statement tests passed with {core.calls} Core calls.")


if __name__ == "__main__":
    main()
