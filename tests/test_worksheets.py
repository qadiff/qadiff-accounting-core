#!/usr/bin/env python3
"""Compare calculateWorksheet, calculateEntryTotals and calculateCostVolumeProfit with an independent model.

The model below is written from docs/SPEC.md section 13 (and sections 3 and 8), not from the Lean definitions.
"""
import argparse
import copy
import json
import random
from fractions import Fraction

from core_process import CoreProcess, DEFAULT_BINARY, expect_rejection
from test_rates import reference

INCOME_KINDS = ("revenue", "expense")
MODES = ("floor", "ceiling", "towardZero", "awayFromZero", "halfAwayFromZero")


# ----------------------------------------------------------------------------- independent model

def side(balance):
    """A signed balance as a (debit, credit) pair of nonnegative magnitudes."""
    return (balance, 0) if balance >= 0 else (0, -balance)


def turnover(postings):
    """Gross debit and credit magnitudes of signed amounts."""
    amounts = [int(p["amount"]) for p in postings]
    return sum(a for a in amounts if a > 0), sum(-a for a in amounts if a < 0)


def model_worksheet(data, reporting, adjusting):
    kinds = {a["account"]: a["kind"] for a in reporting["accounts"]}
    adjusting = set(adjusting)
    result = {"worksheets": {}, "accountLedgers": {}, "entryTotals": {}}
    for unit in (u["id"] for u in data["units"]):
        keys = []  # accounts with an opening or journal posting in this unit
        for posting in data["opening"] + [p for e in data["entries"] for p in e["postings"]]:
            if posting["unit"] == unit and posting["account"] not in keys:
                keys.append(posting["account"])
        rows, totals = {}, [0] * 8
        trial_balance = dict(opening=0, debit=0, credit=0, closing=0)
        for account in keys:
            opening = sum(int(p["amount"]) for p in data["opening"] if p["unit"] == unit and p["account"] == account)

            def mine(entry):
                return [p for p in entry["postings"] if p["unit"] == unit and p["account"] == account]

            plain = [p for e in data["entries"] if e["id"] not in adjusting for p in mine(e)]
            adjust = [p for e in data["entries"] if e["id"] in adjusting for p in mine(e)]
            unadjusted = opening + sum(int(p["amount"]) for p in plain)
            adjustment = turnover(adjust)
            adjusted = unadjusted + adjustment[0] - adjustment[1]
            row = dict(trial=side(unadjusted), adjustment=adjustment,
                       income=(0, 0), position=(0, 0))
            row["income" if kinds[account] in INCOME_KINDS else "position"] = side(adjusted)
            rows[account] = row
            for index, pair in enumerate((row["trial"], row["adjustment"], row["income"], row["position"])):
                totals[2 * index] += pair[0]
                totals[2 * index + 1] += pair[1]
            everything = [p for e in data["entries"] for p in mine(e)]
            debit, credit = turnover(everything)
            trial_balance["opening"] += opening
            trial_balance["debit"] += debit
            trial_balance["credit"] += credit
            trial_balance["closing"] += opening + debit - credit

            lines, balance = {}, opening
            for entry in data["entries"]:
                posted = mine(entry)
                if posted:
                    d, c = turnover(posted)
                    balance += d - c
                    lines[entry["id"]] = dict(entry=entry["id"], debit=str(d), credit=str(c), balance=str(balance))
            result["accountLedgers"][(account, unit)] = dict(
                account=account, unit=unit, opening=str(opening), lines=list(lines.values()), closing=str(balance))
        profit = sum(r["income"][1] - r["income"][0] for r in rows.values())
        line_income, line_position = side(profit), side(-profit)
        totals[4] += line_income[0]
        totals[5] += line_income[1]
        totals[6] += line_position[0]
        totals[7] += line_position[1]
        result["worksheets"][unit] = dict(rows=rows, profit=profit, profitLine=(line_income, line_position),
                                          totals=totals, trialBalance=trial_balance)
        assert totals[4] == totals[5] and totals[6] == totals[7] and totals[0] == totals[1] \
            and totals[2] == totals[3], "model: a column pair disagrees"
    result["entryTotals"] = model_entry_totals(data["units"], data["entries"])
    return result


def model_entry_totals(units, entries):
    totals = {}
    for entry in entries:
        for unit in (u["id"] for u in units):
            used = [p for p in entry["postings"] if p["unit"] == unit]
            if used:
                debit, credit = turnover(used)
                totals[(entry["id"], unit)] = dict(entry=entry["id"], unit=unit, debit=str(debit),
                                                   credit=str(credit), balanced=debit == credit)
    return totals


def columns(prefix_pairs):
    names = ("trial", "adjustment", "income", "position")
    out = {}
    for name, (debit, credit) in zip(names, prefix_pairs):
        out[name + "Debit"], out[name + "Credit"] = str(debit), str(credit)
    return out


def compare_worksheet_result(result, model, label):
    assert len(result["worksheets"]) == len(model["worksheets"]), label
    for sheet in result["worksheets"]:
        expected = model["worksheets"][sheet["unit"]]
        got_rows = {r["account"]: r for r in sheet["rows"]}
        assert len(got_rows) == len(sheet["rows"]) == len(expected["rows"]), (label, sheet["unit"])
        for account, row in expected["rows"].items():
            want = columns((row["trial"], row["adjustment"], row["income"], row["position"]))
            got = {k: v for k, v in got_rows[account].items() if k != "account"}
            assert got == want, (label, sheet["unit"], account, got, want)
        assert sheet["profit"] == str(expected["profit"]), (label, sheet["profit"], expected["profit"])
        income, position = expected["profitLine"]
        assert sheet["profitLine"] == dict(incomeDebit=str(income[0]), incomeCredit=str(income[1]),
                                           positionDebit=str(position[0]), positionCredit=str(position[1])), label
        t = expected["totals"]
        assert sheet["totals"] == columns(((t[0], t[1]), (t[2], t[3]), (t[4], t[5]), (t[6], t[7]))), (label, sheet["totals"], t)
        assert sheet["trialBalance"] == {k: str(v) for k, v in expected["trialBalance"].items()}, label
        statement = next(s for s in result["statements"] if s["unit"] == sheet["unit"])["balanceSheet"]
        assert sheet["liabilitiesAndEquity"] == str(int(statement["liabilities"]["total"]) +
                                                    int(statement["totalEquity"])), label
    got_ledgers = {(l["account"], l["unit"]): l for l in result["accountLedgers"]}
    assert len(got_ledgers) == len(result["accountLedgers"]) == len(model["accountLedgers"]), label
    for key, ledger in model["accountLedgers"].items():
        assert got_ledgers[key] == ledger, (label, key, got_ledgers[key], ledger)  # includes line order
    compare_entry_totals(result["entryTotals"], model["entryTotals"], label)


def compare_entry_totals(got, expected, label):
    keyed = {(t["entry"], t["unit"]): t for t in got}
    assert len(keyed) == len(got) == len(expected), (label, got, expected)
    for key, total in expected.items():
        assert keyed[key] == total, (label, key, keyed[key], total)


def model_cvp(data):
    price, variable, fixed = (int(data[name]) for name in ("price", "variableCost", "fixedCost"))
    top = int(data["maxQuantity"])
    rows = [dict(quantity=q, sales=str(price * q), totalCost=str(fixed + variable * q),
                 profit=str(price * q - fixed - variable * q)) for q in range(top + 1)]
    maximum = max(price * top, fixed + variable * top)
    whole = dict(mode=data["rounding"]["mode"], scale=0)
    ticks = [reference(dict(amount=str(maximum * k), sourceScale=0, numerator="1", denominator="4",
                            rounding=whole))["amount"] for k in range(5)]
    expected = dict(rows=rows, maxAmount=str(maximum), ticks=ticks)
    if price > variable:
        quantity = Fraction(fixed, price - variable)
        expected["breakEven"] = dict(quantity=rounded_fraction(quantity, data["rounding"]),
                                     sales=rounded_fraction(price * quantity, data["rounding"]))
    return expected


def rounded_fraction(value, rule):
    """Exact fraction in lowest terms (Fraction normalizes) with its rounded amount, like test_rates.reference."""
    amount = reference(dict(amount=str(value.numerator), sourceScale=0, numerator="1",
                            denominator=str(value.denominator), rounding=rule))["amount"]
    return dict(numerator=str(value.numerator), denominator=str(value.denominator), amount=amount, scale=rule["scale"])


# ----------------------------------------------------------------------------- request helpers

def worksheet_request(data, reporting, adjusting):
    return dict(protocolVersion=1, operation="calculateWorksheet", input=data, reporting=reporting,
                adjustingEntries=adjusting)


def run_worksheet(core, data, reporting, adjusting, label):
    response = core.submit_json(worksheet_request(data, reporting, adjusting))
    assert response["ok"] is True, (label, response)
    result = response["result"]
    compare_worksheet_result(result, model_worksheet(data, reporting, adjusting), label)
    # statements and ledger are exactly what the existing operations return.
    statements = core.submit_json(dict(protocolVersion=1, operation="calculateStatements", input=data, reporting=reporting))
    ledger = core.request("calculate", data)
    assert result["statements"] == statements["result"]["statements"], (label, "statements")
    assert result["ledger"] == ledger["result"], (label, "ledger")
    return result


def posting(account, unit, amount):
    return dict(account=account, unit=unit, amount=str(amount))


def reporting_for(data, kinds, default="asset"):
    """Classification for every account used and operating allocations for the nonzero cash postings."""
    accounts = sorted({p["account"] for p in data["opening"]} |
                      {p["account"] for e in data["entries"] for p in e["postings"]})
    allocations = []
    for entry in data["entries"]:
        for index, p in enumerate(entry["postings"]):
            if kinds.get(p["account"], default) == "cash" and int(p["amount"]) != 0:
                allocations.append(dict(entryId=entry["id"], postingIndex=index,
                                        parts=[dict(activity="operating", amount=p["amount"])]))
    return dict(accounts=[dict(account=a, kind=kinds.get(a, default)) for a in accounts], cashAllocations=allocations)


# ----------------------------------------------------------------------------- fixed fixtures

# Curriculum lesson "g3-eight-column-worksheet" (adjusting entries e4, e5, e6), copied as plain data.
LESSON_INPUT = {
    "units": [{"id": "JPY", "scale": 0}],
    "opening": [posting("cash", "JPY", 52000), posting("inventory", "JPY", 11000),
                posting("ap", "JPY", -9000), posting("capital", "JPY", -54000)],
    "entries": [
        {"id": "e1", "postings": [posting("cash", "JPY", 30000), posting("sales", "JPY", -30000)]},
        {"id": "e2", "postings": [posting("purchases", "JPY", 22000), posting("ap", "JPY", -22000)]},
        {"id": "e3", "postings": [posting("communications", "JPY", 6000), posting("cash", "JPY", -6000)]},
        {"id": "e4", "postings": [posting("purchases", "JPY", 11000), posting("inventory", "JPY", -11000)]},
        {"id": "e5", "postings": [posting("inventory", "JPY", 8000), posting("purchases", "JPY", -8000)]},
        {"id": "e6", "postings": [posting("supplies", "JPY", 1400), posting("communications", "JPY", -1400)]},
    ],
}
LESSON_KINDS = {"ap": "liability", "capital": "equity", "cash": "cash", "communications": "expense",
                "inventory": "asset", "purchases": "expense", "sales": "revenue", "supplies": "asset"}


def verify_lesson(core):
    reporting = reporting_for(LESSON_INPUT, LESSON_KINDS)
    result = run_worksheet(core, LESSON_INPUT, reporting, ["e4", "e5", "e6"], "lesson")
    sheet = result["worksheets"][0]
    rows = {r["account"]: r for r in sheet["rows"]}
    order = ("trialDebit", "trialCredit", "adjustmentDebit", "adjustmentCredit",
             "incomeDebit", "incomeCredit", "positionDebit", "positionCredit")
    # Hand-checked figures (browser test of the lesson): the eight columns of two rows and the profit.
    assert [rows["purchases"][k] for k in order] == ["22000", "0", "11000", "8000", "25000", "0", "0", "0"], rows["purchases"]
    assert [rows["communications"][k] for k in order] == ["6000", "0", "0", "1400", "4600", "0", "0", "0"], rows["communications"]
    assert sheet["profit"] == "400", sheet["profit"]
    assert sheet["profitLine"] == dict(incomeDebit="400", incomeCredit="0", positionDebit="0", positionCredit="400")
    # Without adjusting entries everything sits in the trial columns, and the adjustment columns are zero.
    plain = run_worksheet(core, LESSON_INPUT, reporting, [], "lesson-plain")
    assert all(r["adjustmentDebit"] == r["adjustmentCredit"] == "0" for r in plain["worksheets"][0]["rows"])


def two_unit_fixture():
    units = [{"id": "JPY", "scale": 0}, {"id": "USD", "scale": 2}, {"id": "EMPTY", "scale": 0}]
    data = dict(units=units,
                opening=[posting("cash", "JPY", 1000), posting("capital", "JPY", -1000),
                         posting("cash", "USD", 500), posting("capital", "USD", -500),
                         posting("wages", "JPY", 70), posting("sales", "JPY", -70)],
                entries=[
                    # several postings to the same account in one entry, in two units
                    {"id": "multi", "postings": [posting("cash", "JPY", 300), posting("cash", "JPY", -100),
                                                 posting("sales", "JPY", -250), posting("fees", "JPY", 50),
                                                 posting("cash", "USD", 40), posting("sales", "USD", -40)]},
                    {"id": "adj-accrual", "postings": [posting("wages", "JPY", 120), posting("accrued", "JPY", -120)]},
                    {"id": "adj-prepaid", "postings": [posting("rent", "USD", 25), posting("prepaid", "USD", -25),
                                                       posting("rent", "USD", -5), posting("prepaid", "USD", 5)]},
                    {"id": "zero", "postings": [posting("cash", "JPY", 0), posting("sales", "JPY", 0)]},
                    {"id": "sale2", "postings": [posting("cash", "JPY", 60), posting("sales", "JPY", -60)]},
                ])
    kinds = {"cash": "cash", "capital": "equity", "sales": "revenue", "wages": "expense", "fees": "expense",
             "accrued": "liability", "rent": "expense", "prepaid": "asset"}
    return data, reporting_for(data, kinds), kinds


def verify_multi_unit(core):
    data, reporting, kinds = two_unit_fixture()
    for adjusting in ([], ["adj-accrual"], ["adj-accrual", "adj-prepaid"], ["zero", "multi"],
                      [e["id"] for e in data["entries"]]):
        run_worksheet(core, data, reporting, adjusting, f"multi-{adjusting}")
    # An account that appears only in an adjusting entry has a zero trial balance and a nonzero adjustment.
    result = run_worksheet(core, data, reporting, ["adj-accrual"], "adjusting-only")
    jpy = next(s for s in result["worksheets"] if s["unit"] == "JPY")
    accrued = next(r for r in jpy["rows"] if r["account"] == "accrued")
    assert (accrued["trialDebit"], accrued["trialCredit"], accrued["adjustmentCredit"], accrued["positionCredit"]) == \
        ("0", "0", "120", "120"), accrued
    empty = next(s for s in result["worksheets"] if s["unit"] == "EMPTY")
    assert empty["rows"] == [] and empty["profit"] == "0" and empty["profitLine"] == dict(
        incomeDebit="0", incomeCredit="0", positionDebit="0", positionCredit="0"), empty
    assert all(v == "0" for v in empty["totals"].values()) and all(v == "0" for v in empty["trialBalance"].values())


def profit_case(core, label, sales, expense, expected):
    """Single-unit ledger with one revenue and one expense entry; checks profit, loss and zero profit."""
    data = dict(units=[{"id": "JPY", "scale": 0}], opening=[],
                entries=[{"id": "s", "postings": [posting("cash", "JPY", sales), posting("sales", "JPY", -sales)]},
                         {"id": "x", "postings": [posting("rent", "JPY", expense), posting("cash", "JPY", -expense)]}])
    kinds = {"cash": "cash", "sales": "revenue", "rent": "expense"}
    result = run_worksheet(core, data, reporting_for(data, kinds), [], label)
    sheet = result["worksheets"][0]
    assert sheet["profit"] == str(expected), (label, sheet["profit"])
    return sheet


def verify_profit_cases(core):
    profit = profit_case(core, "profit", 1000, 600, 400)
    assert profit["profitLine"]["incomeDebit"] == "400" and profit["profitLine"]["positionCredit"] == "400"
    loss = profit_case(core, "loss", 600, 1000, -400)
    assert loss["profitLine"]["incomeCredit"] == "400" and loss["profitLine"]["positionDebit"] == "400"
    zero = profit_case(core, "zero", 500, 500, 0)
    assert set(zero["profitLine"].values()) == {"0"}


def random_ledger(rng):
    units = [dict(id=name, scale=scale) for name, scale in rng.sample([("JPY", 0), ("USD", 2), ("EUR", 2), ("KWD", 3)],
                                                                    rng.randint(1, 3))]
    accounts = {f"a{i}": rng.choice(["cash", "asset", "liability", "equity", "revenue", "expense"]) for i in range(8)}
    names = sorted(accounts)

    def balanced(unit, count):
        amounts = [rng.choice([0, rng.randint(-5000, 5000)]) for _ in range(count)]
        amounts.append(-sum(amounts))
        return [posting(rng.choice(names), unit, amount) for amount in amounts]

    opening, seen = [], set()
    for unit in units:
        for p in balanced(unit["id"], rng.randint(0, 4)):
            if (p["account"], unit["id"]) not in seen:
                seen.add((p["account"], unit["id"]))
                opening.append(p)
        # drop postings removed above could unbalance: rebalance with unique fresh accounts
        total = sum(int(p["amount"]) for p in opening if p["unit"] == unit["id"])
        if total:
            fresh = next(n for n in names if (n, unit["id"]) not in seen)
            seen.add((fresh, unit["id"]))
            opening.append(posting(fresh, unit["id"], -total))
    entries = []
    for index in range(rng.randint(1, 9)):
        postings = []
        for unit in rng.sample(units, rng.randint(1, len(units))):
            postings += balanced(unit["id"], rng.randint(1, 3))
        rng.shuffle(postings)
        entries.append(dict(id=f"e{index}", postings=postings))
    adjusting = [e["id"] for e in entries if rng.random() < 0.4]
    rng.shuffle(adjusting)
    data = dict(units=units, opening=opening, entries=entries)
    return data, reporting_for(data, accounts), adjusting


def verify_random(core):
    rng = random.Random(20261125)
    for case in range(40):
        data, reporting, adjusting = random_ledger(rng)
        run_worksheet(core, data, reporting, adjusting, f"random-{case}")


def verify_worksheet_rejections(core):
    data, reporting, _ = two_unit_fixture()

    def reject(code, request=None, **changes):
        request = copy.deepcopy(request or worksheet_request(data, reporting, ["adj-accrual"]))
        request.update(changes)
        expect_rejection(core.submit_json(request), code)

    reject("ADJUSTING_ENTRIES", adjustingEntries=["no-such-entry"])
    reject("ADJUSTING_ENTRIES", adjustingEntries=["adj-accrual", "adj-accrual"])
    reject("ADJUSTING_ENTRIES", adjustingEntries=["adj-accrual", "no-such-entry"])
    unbalanced = copy.deepcopy(data)
    unbalanced["entries"][1]["postings"][0]["amount"] = "121"
    reject("UNBALANCED_ENTRY", input=unbalanced)
    missing = copy.deepcopy(reporting)
    missing["accounts"] = [a for a in missing["accounts"] if a["account"] != "accrued"]
    reject("MISSING_ACCOUNT_CLASSIFICATION", reporting=missing)
    reject("FIELDS", surprise=1)
    request = worksheet_request(data, reporting, [])
    del request["adjustingEntries"]
    reject("FIELDS", request)
    request = worksheet_request(data, reporting, [])
    del request["reporting"]
    reject("FIELDS", request)
    raw = json.dumps(worksheet_request(data, reporting, []))
    expect_rejection(core.submit(raw[:-1] + ', "adjustingEntries": []}'), "DUPLICATE_PROPERTY")
    expect_rejection(core.submit(raw[:-1] + ', "\\u0061djustingEntries": ["x"]}'), "DUPLICATE_PROPERTY")


# ----------------------------------------------------------------------------- entry totals

def entry_totals_request(units, entries):
    return dict(protocolVersion=1, operation="calculateEntryTotals", units=units, entries=entries)


def verify_entry_totals(core):
    units = [{"id": "JPY", "scale": 0}, {"id": "USD", "scale": 2}, {"id": "UNUSED", "scale": 1}]
    entries = [
        {"id": "draft", "postings": [posting("a", "JPY", 100), posting("b", "JPY", -40)]},        # unbalanced
        {"id": "two-units", "postings": [posting("a", "JPY", 10), posting("b", "JPY", -10),
                                         posting("a", "USD", 7), posting("b", "USD", -9)]},        # unbalanced in USD only
        {"id": "zero", "postings": [posting("a", "JPY", 0)]},
        {"id": "same", "postings": [posting("a", "USD", 5), posting("a", "USD", -5), posting("a", "USD", 3),
                                    posting("b", "USD", -3)]},
        {"id": "credit-only", "postings": [posting("a", "USD", -12)]},
    ]
    response = core.submit_json(entry_totals_request(units, entries))
    assert response["ok"] is True and list(response["result"]) == ["lines", "totals"], response
    # Every posting, in order, as nonnegative columns whose difference is its amount.
    assert response["result"]["lines"] == [
        dict(entry=e["id"], account=p["account"], unit=p["unit"], debit=str(max(int(p["amount"]), 0)),
             credit=str(max(-int(p["amount"]), 0)))
        for e in entries for p in e["postings"]], response
    expected = model_entry_totals(units, entries)
    compare_entry_totals(response["result"]["totals"], expected, "entry-totals")
    assert expected[("draft", "JPY")] == dict(entry="draft", unit="JPY", debit="100", credit="40", balanced=False)
    assert expected[("zero", "JPY")]["balanced"] is True and ("zero", "USD") not in expected
    assert expected[("two-units", "JPY")]["balanced"] and not expected[("two-units", "USD")]["balanced"]
    response = core.submit_json(entry_totals_request(units, []))
    assert response["ok"] is True and response["result"] == {"lines": [], "totals": []}, response
    # Totals of a validated ledger agree with the worksheet's entryTotals and are all balanced.
    data, reporting, _ = two_unit_fixture()
    direct = core.submit_json(entry_totals_request(data["units"], data["entries"]))["result"]["totals"]
    via_worksheet = run_worksheet(core, data, reporting, [], "totals-fixture")["entryTotals"]
    compare_entry_totals(direct, {(t["entry"], t["unit"]): t for t in via_worksheet}, "totals-vs-worksheet")
    assert all(t["balanced"] for t in direct)

    def reject(code, units=units, entries=entries, **changes):
        request = dict(entry_totals_request(units, entries), **changes)
        expect_rejection(core.submit_json(request), code)

    reject("UNKNOWN_UNIT", entries=[{"id": "x", "postings": [posting("a", "GBP", 1)]}])
    reject("DUPLICATE_ENTRY_ID", entries=[entries[0], entries[0]])
    reject("UNIT_DEFINITIONS", units=[units[0], units[0]])
    reject("UNIT_DEFINITIONS", units=[])
    reject("EMPTY_ENTRY", entries=[{"id": "x", "postings": []}])
    for bad in ("01", "-0", "1.5", "", "+1", "9" * 1025):
        reject("AMOUNT", entries=[{"id": "x", "postings": [posting("a", "JPY", bad)]}])
    numeric = core.submit_json(entry_totals_request(units, [{"id": "x", "postings": [dict(account="a", unit="JPY", amount=5)]}]))
    assert numeric["ok"] is False, numeric  # a JSON number is not an amount string (diagnostic has no code)
    reject("FIELDS", surprise=1)
    request = entry_totals_request(units, entries)
    del request["units"]
    expect_rejection(core.submit_json(request), "FIELDS")
    expect_rejection(core.submit(json.dumps(entry_totals_request(units, entries))[:-1] + ', "units": []}'),
                     "DUPLICATE_PROPERTY")


# ----------------------------------------------------------------------------- cost-volume-profit

def cvp_request(price_, variable, fixed, maximum, mode="halfAwayFromZero", scale=0, **changes):
    price = price_
    return dict(dict(protocolVersion=1, operation="calculateCostVolumeProfit", price=str(price),
                     variableCost=str(variable), fixedCost=str(fixed), maxQuantity=maximum,
                     rounding=dict(mode=mode, scale=scale)), **changes)


def run_cvp(core, request):
    response = core.submit_json(request)
    assert response["ok"] is True, (request, response)
    body = {k: v for k, v in request.items() if k not in ("protocolVersion", "operation")}
    expected = model_cvp(body)
    result = response["result"]
    assert result["rows"] == expected["rows"], request
    assert result["maxAmount"] == expected["maxAmount"], (request, result["maxAmount"], expected["maxAmount"])
    assert result["ticks"] == expected["ticks"], (request, result["ticks"], expected["ticks"])
    assert result.get("breakEven") == expected.get("breakEven"), (request, result.get("breakEven"), expected.get("breakEven"))
    assert set(result) == set(expected), (request, set(result))
    return result


def verify_cvp(core):
    fixed = run_cvp(core, cvp_request(1200, 720, 96000, 400))
    assert fixed["rows"][400] == dict(quantity=400, sales="480000", totalCost="384000", profit="96000")
    assert fixed["rows"][200]["profit"] == "0"
    assert fixed["breakEven"]["quantity"] == dict(numerator="200", denominator="1", amount="200", scale=0)
    assert fixed["breakEven"]["sales"] == dict(numerator="240000", denominator="1", amount="240000", scale=0)
    assert fixed["maxAmount"] == "480000"
    third = run_cvp(core, cvp_request(7, 4, 10, 10, mode="floor"))
    assert third["breakEven"]["quantity"] == dict(numerator="10", denominator="3", amount="3", scale=0)
    assert third["breakEven"]["sales"] == dict(numerator="70", denominator="3", amount="23", scale=0)
    for mode in MODES:
        for scale in (0, 1, 2, 18):
            run_cvp(core, cvp_request(7, 4, 10, 5, mode, scale))
            run_cvp(core, cvp_request(7, 4, -10, 5, mode, scale))   # negative break-even
            run_cvp(core, cvp_request(-3, -9, 25, 5, mode, scale))   # negative price, price > variable cost
            run_cvp(core, cvp_request(1000, 3, 12345, 3, mode, scale))
    # Fractions are in lowest terms even when numerator and denominator share a factor.
    reduced = run_cvp(core, cvp_request(10, 4, 18, 2, "ceiling", 0))
    assert reduced["breakEven"]["quantity"]["numerator"] == "3" and reduced["breakEven"]["quantity"]["denominator"] == "1"
    half = run_cvp(core, cvp_request(10, 4, 9, 2, "halfAwayFromZero", 0))
    assert (half["breakEven"]["quantity"]["numerator"], half["breakEven"]["quantity"]["denominator"],
            half["breakEven"]["quantity"]["amount"]) == ("3", "2", "2")
    # No break-even when price does not exceed the variable cost.
    for price, variable in ((4, 4), (3, 4), (-5, -5), (0, 0), (-6, -5)):
        assert "breakEven" not in run_cvp(core, cvp_request(price, variable, 100, 3))
    # Fixed cost zero breaks even at quantity zero.
    zero_fixed = run_cvp(core, cvp_request(5, 2, 0, 3))
    assert zero_fixed["breakEven"]["quantity"]["numerator"] == "0" and zero_fixed["breakEven"]["quantity"]["denominator"] == "1"
    # maxQuantity zero: one row at quantity 0.
    only = run_cvp(core, cvp_request(9, 2, 50, 0))
    assert only["rows"] == [dict(quantity=0, sales="0", totalCost="50", profit="-50")] and only["maxAmount"] == "50"
    loss_amount = run_cvp(core, cvp_request(1, 9, 0, 0))
    assert loss_amount["maxAmount"] == "0"
    # Limits: 64 character amounts and 100000 rows.
    big = "9" * 64
    run_cvp(core, cvp_request(big, 1, big, 2))
    run_cvp(core, cvp_request("-" + "9" * 63, "-" + "9" * 63, big, 1))
    top = core.submit_json(cvp_request(3, 1, 1000, 100000))["result"]
    assert len(top["rows"]) == 100001 and top["rows"][100000] == dict(
        quantity=100000, sales="300000", totalCost="101000", profit="199000")
    assert top["rows"] == model_cvp(dict(price="3", variableCost="1", fixedCost="1000", maxQuantity=100000,
                                         rounding=dict(mode="floor", scale=0)))["rows"]
    assert top["breakEven"]["quantity"] == dict(numerator="500", denominator="1", amount="500", scale=0)

    def reject(code, request):
        expect_rejection(core.submit_json(request), code)

    for field in ("price", "variableCost", "fixedCost"):
        reject("CVP_AMOUNT", cvp_request(1, 1, 1, 1, **{field: "1" * 65}))
        reject("CVP_AMOUNT", cvp_request(1, 1, 1, 1, **{field: "-" + "1" * 64}))
        reject("AMOUNT", cvp_request(1, 1, 1, 1, **{field: "01"}))
        reject("AMOUNT", cvp_request(1, 1, 1, 1, **{field: "-0"}))
        assert core.submit_json(cvp_request(1, 1, 1, 1, **{field: 5}))["ok"] is False
    for quantity in (100001, -1, 1.5, "5", None, True):
        reject("CVP_QUANTITY", cvp_request(1, 1, 1, quantity))
    run_cvp(core, cvp_request(1, 1, 1, 2.0))
    reject("ROUNDING_MODE", cvp_request(1, 1, 1, 1, mode="halfEven"))
    reject("RATE_SCALE", cvp_request(1, 1, 1, 1, scale=19))
    reject("FIELDS", cvp_request(1, 1, 1, 1, surprise=1))
    incomplete = cvp_request(1, 1, 1, 1)
    del incomplete["fixedCost"]
    reject("FIELDS", incomplete)
    raw = json.dumps(cvp_request(1, 1, 1, 1))
    expect_rejection(core.submit(raw[:-1] + ', "price": "2"}'), "DUPLICATE_PROPERTY")


def verify_limits_and_profit(core):
    """Oversized totals are rejected, and the profit line includes unclosed opening income."""
    nines = "9" * 1023
    postings = [{"account": f"d{i}", "unit": "JPY", "amount": nines} for i in range(100)] + \
        [{"account": f"c{i}", "unit": "JPY", "amount": "-" + nines} for i in range(100)]
    data = {"units": [{"id": "JPY", "scale": 0}], "opening": [], "entries": [{"id": "big", "postings": postings}]}
    reporting = {"accounts": [{"account": p["account"], "kind": "asset"} for p in postings], "cashAllocations": []}
    expect_rejection(core.submit_json(worksheet_request(data, reporting, [])), "LIMIT_RESULT")
    expect_rejection(core.submit_json(entry_totals_request(data["units"], data["entries"])), "LIMIT_RESULT")
    jpy = lambda account, amount: {"account": account, "unit": "JPY", "amount": amount}
    data = {"units": [{"id": "JPY", "scale": 0}], "opening": [jpy("cash", "100"), jpy("sales", "-100")],
            "entries": [{"id": "e1", "postings": [jpy("cash", "5"), jpy("sales", "-5")]}]}
    reporting = {"accounts": [{"account": "cash", "kind": "cash"}, {"account": "sales", "kind": "revenue"}],
                 "cashAllocations": [{"entryId": "e1", "postingIndex": 0, "parts": [{"activity": "operating", "amount": "5"}]}]}
    response = core.submit_json(worksheet_request(data, reporting, ["e1"]))
    assert response["ok"] is True, response
    statement = response["result"]["statements"][0]
    expected = int(statement["profitAndLoss"]["netIncome"]) + int(statement["balanceSheet"]["openingUnclosedIncome"])
    assert response["result"]["worksheets"][0]["profit"] == str(expected) == "105", response["result"]["worksheets"]


def verify_running_balance_limit(core):
    """A running balance can exceed every row and total: borrowing 1 against a credit opening of 1023 nines takes
    the loan to -10^1023, which needs 1025 characters, so the worksheet is rejected although its rows fit."""
    nines = "9" * 1023
    data = {"units": [{"id": "JPY", "scale": 0}],
            "opening": [posting("cash", "JPY", nines), posting("loan", "JPY", "-" + nines)],
            "entries": [{"id": "borrow", "postings": [posting("cash", "JPY", 1), posting("loan", "JPY", -1)]},
                        {"id": "repay", "postings": [posting("loan", "JPY", 1), posting("cash", "JPY", -1)]}]}
    assert core.request("calculate", data)["ok"] is True
    expect_rejection(core.submit_json(worksheet_request(data, reporting_for(data, {"loan": "liability"}), [])),
                     "LIMIT_RESULT")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default=DEFAULT_BINARY)
    core = CoreProcess(parser.parse_args().binary)
    verify_lesson(core)
    verify_multi_unit(core)
    verify_profit_cases(core)
    verify_random(core)
    verify_worksheet_rejections(core)
    verify_entry_totals(core)
    verify_cvp(core)
    verify_limits_and_profit(core)
    verify_running_balance_limit(core)
    print(f"Worksheet tests passed with {core.calls} Core calls.")


if __name__ == "__main__":
    main()
