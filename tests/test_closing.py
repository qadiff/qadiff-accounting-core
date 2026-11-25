#!/usr/bin/env python3
"""Check closing, candidate mutations and re-opening with the native executable."""
import copy
import json

from core_process import CoreProcess, ROOT, expect_rejection, expect_verdict


def check_book(core, source):
    request = copy.deepcopy(source)
    data = request["input"]
    before = core.request("calculate", data)["result"]
    temporary = set(request["closing"]["temporaryAccounts"])
    destination = request["closing"]["clearingAccount"]
    balances = {(row["account"], row["unit"]): int(row["closing"]) for row in before["rows"]}
    expected = dict(balances)
    for (account, unit), amount in balances.items():
        if account in temporary:
            expected[(account, unit)] = 0
            expected[(destination, unit)] = expected.get((destination, unit), 0) + amount

    result = core.submit_json(request)["result"]
    closing = result["closingEntries"]
    closed = result["ledger"]
    assert { (row["account"], row["unit"]): int(row["closing"]) for row in closed["rows"] if int(row["closing"]) } == {
        key: value for key, value in expected.items() if value
    }
    if closing:
        assert len(closing) == 1 and closing[0]["id"] == request["closing"]["entryId"]
        for unit in data["units"]:
            assert sum(int(p["amount"]) for p in closing[0]["postings"] if p["unit"] == unit["id"]) == 0

    replay = dict(data, entries=data["entries"] + closing)
    assert core.request("calculate", replay)["result"] == closed
    rerun = core.submit_json(dict(request, input=replay, closing=dict(request["closing"], entryId="repeat")))
    assert rerun["result"] == dict(result, closingEntries=[])

    following = core.request("calculate", dict(data, opening=closed["carryForward"], entries=[]))["result"]
    assert { (row["account"], row["unit"]): int(row["opening"]) for row in following["rows"] } == {
        key: value for key, value in expected.items() if value
    }
    assert all(row["opening"] == row["closing"] and row["debit"] == row["credit"] == "0" for row in following["rows"])

    check = dict(request, operation="checkClosing")
    reordered = copy.deepcopy(result)
    reordered["ledger"]["rows"].reverse()
    reordered["ledger"]["carryForward"].reverse()
    expect_verdict(core.submit_json(dict(check, result=reordered)), valid=True)
    candidate = copy.deepcopy(result)
    candidate["ledger"]["carryForward"][0]["amount"] = "4"
    expect_verdict(core.submit_json(dict(check, result=candidate)), valid=False, errors=["CLOSING_MISMATCH"])
    if closing:
        for invalid in ([], [dict(closing[0], id="different-entry")]):
            expect_verdict(core.submit_json(dict(check, result=dict(result, closingEntries=invalid))),
                           valid=False, errors=["CLOSING_MISMATCH"])
    return result


def main():
    core = CoreProcess()
    request = json.loads((ROOT / "examples/calculate-closing.json").read_text(encoding="utf-8"))
    result = check_book(core, request)
    retained = [p for p in result["ledger"]["carryForward"] if p["account"] == "retained"]
    assert retained == [dict(account="retained", unit="JPY", amount="-3200"),
                        dict(account="retained", unit="USD", amount="100")]
    check_book(core, dict(request, closing=dict(request["closing"], temporaryAccounts=[])))
    neutral = copy.deepcopy(request)
    neutral["input"]["entries"][1]["postings"][2]["amount"] = "150"
    neutral["input"]["entries"][1]["postings"][3]["amount"] = "-150"
    assert not any(p["account"] == "retained" and p["unit"] == "USD"
                   for p in check_book(core, neutral)["ledger"]["carryForward"])

    for overrides, code in (({"temporaryAccounts": ["revenue", "revenue"]}, "DUPLICATE_CLOSING_ACCOUNT"),
                            ({"clearingAccount": "expense"}, "CLOSING_ACCOUNT_OVERLAP"),
                            ({"entryId": "sale"}, "DUPLICATE_ENTRY_ID")):
        expect_rejection(core.submit_json(dict(request, closing=dict(request["closing"], **overrides))), code)
    unbalanced = copy.deepcopy(request)
    unbalanced["input"]["entries"][0]["postings"].pop()
    expect_rejection(core.submit_json(unbalanced), "UNBALANCED_ENTRY")

    # A transfer negates a balance, so closing a positive balance of 1024 digits needs 1025 characters. The rows fit,
    # and both operations reject the snapshot before reading any candidate.
    spend = [dict(account="expense", unit="JPY", amount="9" + "0" * 1023)] + \
        [dict(account=f"bank-{i}", unit="JPY", amount="-9" + "0" * 1022) for i in range(10)]
    data = dict(units=[dict(id="JPY", scale=0)], opening=[], entries=[dict(id="spend", postings=spend)])
    assert core.request("calculate", data)["ok"] is True
    oversized = dict(request, input=data,
                     closing=dict(temporaryAccounts=["expense"], clearingAccount="retained", entryId="close"))
    expect_rejection(core.submit_json(oversized), "LIMIT_RESULT")
    expect_rejection(core.submit_json(dict(oversized, operation="checkClosing",
                                           result=dict(closingEntries=[], ledger=dict(rows=[], carryForward=[])))),
                     "LIMIT_RESULT")
    print(f"Closing and re-opening tests passed with {core.calls} Core calls.")


if __name__ == "__main__":
    main()
