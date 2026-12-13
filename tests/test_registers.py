#!/usr/bin/env python3
"""Compare calculateRegister with an independent Fraction oracle written from docs/SPEC.md section 11."""
import argparse
import copy
import json
import random
import re
from fractions import Fraction

from core_process import CoreProcess, DEFAULT_BINARY, ROOT, expect_rejection
from rounding_reference import MODES, round_fraction


# ---------------------------------------------------------------------------
# Oracle (SPEC section 9 rounding and section 11 register rules)
# ---------------------------------------------------------------------------

class Reject(Exception):
    def __init__(self, code, event):
        super().__init__(f"{code}:{event}")
        self.code, self.event = code, event


def posting(account, unit, amount):
    return {"account": account, "unit": unit, "amount": str(amount)}


def clean(postings):
    return [p for p in postings if int(p["amount"]) != 0]


class Oracle:
    """Accumulates openings, entries, movements and balances for one register."""

    def __init__(self, register):
        self.register = register
        self.unit = register["unit"]["id"]
        self.accounts = register["accounts"]
        self.opening = {}
        self.entries = []
        self.movements = []

    def open_post(self, account, amount):
        self.opening[account] = self.opening.get(account, 0) + amount

    def entry(self, event_id, pairs):
        postings = clean([posting(account, self.unit, amount) for account, amount in pairs])
        if postings:
            self.entries.append({"id": event_id, "postings": postings})

    def finish(self, balances, controls):
        """Return the complete expected result; controls is [(account, detail)]."""
        opening = [posting(a, self.unit, v) for a, v in self.opening.items()]
        rows = {}
        for p in opening:
            rows.setdefault(p["account"], [0, 0, 0])[0] += int(p["amount"])
        for entry in self.entries:
            for p in entry["postings"]:
                row = rows.setdefault(p["account"], [0, 0, 0])
                value = int(p["amount"])
                if value > 0:
                    row[1] += value
                else:
                    row[2] -= value
        ledger_rows = [{"account": a, "unit": self.unit, "opening": str(o), "debit": str(d), "credit": str(c),
                        "closing": str(o + d - c)} for a, (o, d, c) in rows.items()]
        carry = [posting(r["account"], self.unit, r["closing"]) for r in ledger_rows if int(r["closing"]) != 0]
        closing = {r["account"]: int(r["closing"]) for r in ledger_rows}
        external = {item["account"]: int(item["amount"]) for item in self.register.get("external", [])}
        reconciliation = []
        for account, detail in controls:
            ledger = closing.get(account, 0)
            item = {"account": account, "detail": str(detail), "ledger": str(ledger),
                    "ledgerDifference": str(ledger - detail), "ledgerMatches": ledger == detail}
            if account in external:
                item.update(external=str(external[account]), externalDifference=str(external[account] - detail),
                            externalMatches=external[account] == detail)
            reconciliation.append(item)
        return {"movements": self.movements, "balances": balances, "opening": opening, "entries": self.entries,
                "ledger": {"rows": ledger_rows, "carryForward": carry}, "reconciliation": reconciliation}


def oracle_documents(register):
    sign = 1 if register["type"] == "receivables" else -1
    accounts, as_of = register["accounts"], register.get("asOfDay")
    o = Oracle(register)
    docs = {}
    parties = []
    for e in register["events"]:
        key = (e["party"], e["document"])
        amount = int(e["amount"])
        if amount <= 0:
            raise Reject("AMOUNT_NOT_POSITIVE", e["id"])
        if e["kind"] in ("opening", "invoice"):
            if key in docs:
                raise Reject("DUPLICATE_DOCUMENT", e["id"])
            docs[key] = {"due": e.get("dueDay"), "original": amount, "balance": amount}
            if e["party"] not in parties:
                parties.append(e["party"])
            if e["kind"] == "opening":
                o.open_post(accounts["control"], sign * amount)
                o.open_post(accounts["openingOffset"], -sign * amount)
            else:
                o.entry(e["id"], [(accounts["control"], sign * amount), (e["offset"], -sign * amount)])
        else:
            if key not in docs:
                raise Reject("UNKNOWN_DOCUMENT", e["id"])
            if amount > docs[key]["balance"]:
                raise Reject("SETTLEMENT_EXCEEDS_BALANCE", e["id"])
            docs[key]["balance"] -= amount
            o.entry(e["id"], [(accounts["control"], -sign * amount), (e["offset"], sign * amount)])
        o.movements.append({"id": e["id"], "kind": e["kind"], "party": e["party"], "document": e["document"],
                            "amount": str(amount), "balance": str(docs[key]["balance"])})
    balances = []
    for party in parties:
        # Every document of the party is listed, settled ones included; only unpaid ones are overdue.
        own = []
        for (p, document), d in docs.items():
            if p != party:
                continue
            item = {"document": document, "original": str(d["original"]), "balance": str(d["balance"])}
            if d["due"] is not None:
                item["dueDay"] = d["due"]
                if as_of is not None and d["balance"] > 0:
                    item["overdueDays"] = max(0, as_of - d["due"])
            own.append(item)
        balances.append({"party": party, "balance": str(sum(int(d["balance"]) for d in own)), "documents": own})
    total = sign * sum(d["balance"] for d in docs.values())
    return o.finish(balances, [(accounts["control"], total)])


def oracle_inventory(register):
    mode, method = register["rounding"], register["method"]
    accounts = register["accounts"]
    o = Oracle(register)
    stock = {}  # item -> list of lots [receipt, quantity, amount, consumed]
    items = []

    def released(lot):
        return round_fraction(Fraction(lot[2] * lot[3], lot[1]), mode)

    def remaining(item):
        lots = stock[item]
        return sum(l[1] - l[3] for l in lots), sum(l[2] - released(l) for l in lots)

    for e in register["events"]:
        item, quantity = e["item"], int(e["quantity"])
        if quantity <= 0:
            raise Reject("QUANTITY_NOT_POSITIVE", e["id"])
        if item not in stock:
            stock[item] = []
            items.append(item)
        allocations = None
        if e["kind"] in ("opening", "receipt"):
            amount = int(e["amount"])
            if amount < 0:
                raise Reject("AMOUNT_NEGATIVE", e["id"])
            lot = [e["id"], quantity, amount, 0]
            if method == "fifo":
                stock[item].append(lot)
            else:
                q, a = remaining(item)
                stock[item] = [[e["id"], q + quantity, a + amount, 0]]
            if e["kind"] == "opening":
                o.open_post(accounts["control"], amount)
                o.open_post(accounts["openingOffset"], -amount)
            else:
                o.entry(e["id"], [(accounts["control"], amount), (e["offset"], -amount)])
        else:
            if quantity > remaining(item)[0]:
                raise Reject("ISSUE_EXCEEDS_STOCK", e["id"])
            allocations, left, amount = [], quantity, 0
            for lot in stock[item]:
                if left == 0:
                    break
                take = min(left, lot[1] - lot[3])
                if take == 0:
                    continue
                before = released(lot)
                lot[3] += take
                cost = released(lot) - before
                left -= take
                amount += cost
                allocation = {"quantity": str(take), "amount": str(cost)}
                if method == "fifo":
                    allocation = {"receipt": lot[0], **allocation}
                allocations.append(allocation)
            stock[item] = [l for l in stock[item] if l[3] < l[1]]
            o.entry(e["id"], [(e["offset"], amount), (accounts["control"], -amount)])
        q, a = remaining(item)
        movement = {"id": e["id"], "kind": e["kind"], "item": item, "quantity": str(quantity),
                    "amount": str(amount), "balanceQuantity": str(q), "balanceAmount": str(a)}
        if allocations is not None:
            movement["allocations"] = allocations
        o.movements.append(movement)
    balances, total = [], 0
    for item in items:
        q, a = remaining(item)
        total += a
        layers = []
        for lot in stock[item]:
            layer = {"quantity": str(lot[1] - lot[3]), "amount": str(lot[2] - released(lot))}
            if method == "fifo":
                layer = {"receipt": lot[0], **layer}
            layers.append(layer)
        balances.append({"item": item, "quantity": str(q), "amount": str(a), "layers": layers})
    return o.finish(balances, [(accounts["control"], total)])


def oracle_assets(register):
    mode, accounts = register["rounding"], register["accounts"]
    o = Oracle(register)
    assets = {}
    order = []

    def step(a, k):
        """Cumulative rounded depreciation after k periods of the current schedule."""
        return round_fraction(Fraction(a["base"] * k, a["span"]), mode) if a["span"] else 0

    for e in register["events"]:
        item = e["item"]
        a = assets.get(item)
        if e["kind"] in ("opening", "acquire"):
            if a is not None:
                raise Reject("DUPLICATE_ASSET", e["id"])
            gross, residual, life = int(e["amount"]), int(e["residual"]), int(e["life"])
            if gross <= 0:
                raise Reject("AMOUNT_NOT_POSITIVE", e["id"])
            if residual < 0:
                raise Reject("RESIDUAL_NEGATIVE", e["id"])
            if e["kind"] == "opening" and int(e["accumulated"]) < 0:
                raise Reject("ACCUMULATED_NEGATIVE", e["id"])
            if residual > gross:
                raise Reject("RESIDUAL_EXCEEDS_GROSS", e["id"])
            if not 1 <= life <= 1200:
                raise Reject("LIFE_RANGE", e["id"])
            accumulated = elapsed = 0
            if e["kind"] == "opening":
                accumulated, elapsed = int(e["accumulated"]), e["periods"]
                if not 0 <= elapsed <= 1200:
                    raise Reject("ELAPSED_RANGE", e["id"])
                if (elapsed > life or accumulated > gross - residual or (elapsed == 0 and accumulated != 0)
                        or (elapsed == life and accumulated != gross - residual)):
                    raise Reject("OPENING_DEPRECIATION", e["id"])
                o.open_post(accounts["cost"], gross)
                o.open_post(accounts["accumulated"], -accumulated)
                o.open_post(accounts["openingOffset"], -(gross - accumulated))
            else:
                o.entry(e["id"], [(accounts["cost"], gross), (e["offset"], -gross)])
            a = assets[item] = {"gross": gross, "residual": residual, "life": life, "elapsed": elapsed,
                                "accumulated": accumulated, "base": gross - residual - accumulated,
                                "span": life - elapsed, "done": 0, "disposed": False}
            order.append(item)
            movement = {}
        elif a is None or a["disposed"]:
            raise Reject("UNKNOWN_ASSET", e["id"])
        elif e["kind"] == "depreciate":
            n = e["periods"]
            if not 1 <= n <= 1200:
                raise Reject("PERIODS_RANGE", e["id"])
            if a["done"] + n > a["span"]:
                raise Reject("DEPRECIATION_EXCEEDS_LIFE", e["id"])
            amount = step(a, a["done"] + n) - step(a, a["done"])
            a["done"] += n
            a["elapsed"] += n
            a["accumulated"] += amount
            o.entry(e["id"], [(e["offset"], amount), (accounts["accumulated"], -amount)])
            movement = {"depreciation": str(amount)}
        else:
            gross = a["gross"]
            cost = int(e["amount"]) if "amount" in e else gross
            if cost <= 0:
                raise Reject("AMOUNT_NOT_POSITIVE", e["id"])
            proceeds = int(e["proceeds"])
            if proceeds < 0:
                raise Reject("PROCEEDS_NEGATIVE", e["id"])
            if cost > gross:
                raise Reject("DISPOSAL_EXCEEDS_COST", e["id"])
            kept_gross = gross - cost
            kept_residual = round_fraction(Fraction(a["residual"] * kept_gross, gross), mode)
            removed_residual = a["residual"] - kept_residual
            removed = round_fraction(Fraction(a["accumulated"] * cost, gross), mode)
            low = max(0, a["accumulated"] + kept_residual - kept_gross)
            high = min(a["accumulated"], cost - removed_residual)
            removed = min(max(removed, low), high)
            gain = proceeds - (cost - removed)
            a["gross"], a["accumulated"], a["residual"] = kept_gross, a["accumulated"] - removed, kept_residual
            a["base"] = kept_gross - a["accumulated"] - kept_residual
            a["span"], a["done"] = a["life"] - a["elapsed"], 0
            if kept_gross == 0:
                a["disposed"] = True
            o.entry(e["id"], [(e["offset"], proceeds), (accounts["accumulated"], removed), (accounts["cost"], -cost),
                              (accounts["gain"] if gain >= 0 else accounts["loss"], -gain)])
            movement = {"disposedCost": str(cost), "disposedAccumulated": str(removed), "proceeds": str(proceeds),
                        "gainOrLoss": str(gain)}
        o.movements.append({"id": e["id"], "kind": e["kind"], "item": item, "gross": str(a["gross"]),
                            "accumulated": str(a["accumulated"]), "bookValue": str(a["gross"] - a["accumulated"]),
                            "elapsed": a["elapsed"], **movement})
    balances = [{"item": i, "gross": str(assets[i]["gross"]), "accumulated": str(assets[i]["accumulated"]),
                 "bookValue": str(assets[i]["gross"] - assets[i]["accumulated"]), "residual": str(assets[i]["residual"]),
                 "life": assets[i]["life"], "elapsed": assets[i]["elapsed"], "disposed": assets[i]["disposed"]}
                for i in order]
    controls = [(accounts["cost"], sum(assets[i]["gross"] for i in order)),
                (accounts["accumulated"], -sum(assets[i]["accumulated"] for i in order))]
    return o.finish(balances, controls)


def oracle(register):
    return {"receivables": oracle_documents, "payables": oracle_documents,
            "inventory": oracle_inventory, "assets": oracle_assets}[register["type"]](register)


def canon(result):
    """Order-insensitive view keyed by id, account, party, document or item (movements keep event order)."""
    result = copy.deepcopy(result)
    for balance in result["balances"]:
        if "documents" in balance:
            balance["documents"].sort(key=lambda d: d["document"])
    result["balances"].sort(key=lambda b: b.get("party", b.get("item")))
    result["opening"].sort(key=lambda p: p["account"])
    for entry in result["entries"]:
        entry["postings"].sort(key=lambda p: (p["account"], int(p["amount"])))
    result["ledger"]["rows"].sort(key=lambda r: r["account"])
    result["ledger"]["carryForward"].sort(key=lambda p: p["account"])
    result["reconciliation"].sort(key=lambda r: r["account"])
    return result


FAILURES = []


def fail(message, category=None):
    """Record a disagreement between Core and the SPEC oracle; main() reports all of them at the end."""
    FAILURES.append((category or message[:60], message))


def first_difference(got, want, path=""):
    if isinstance(got, dict) and isinstance(want, dict):
        for key in sorted(set(got) | set(want)):
            if key not in got or key not in want:
                return f"{path}/{key}: core={got.get(key, '<absent>')!r} oracle={want.get(key, '<absent>')!r}"
            found = first_difference(got[key], want[key], f"{path}/{key}")
            if found:
                return found
    elif isinstance(got, list) and isinstance(want, list):
        if len(got) != len(want):
            return f"{path}: core has {len(got)} items, oracle {len(want)}: core={got!r} oracle={want!r}"
        for index, (a, b) in enumerate(zip(got, want)):
            found = first_difference(a, b, f"{path}[{index}]")
            if found:
                return found
    elif got != want:
        return f"{path}: core={got!r} oracle={want!r}"
    return None


def compare(core, register, label=""):
    request = {"protocolVersion": 1, "operation": "calculateRegister", "register": register}
    response = core.submit_json(request)
    expected = oracle(register)
    if response["ok"] is not True:
        fail(f"{label}: Core rejected a valid register: {response.get('error')}; request {json.dumps(register)}",
             f"{register['type']}: valid register rejected with {response.get('error')}")
        return None
    got, want = canon(response["result"]), canon(expected)
    if got != want:
        difference = first_difference(got, want)
        fail(f"{label}: {difference}; request {json.dumps(register)}",
             f"{register['type']}: result differs at {re.sub(r'[0-9]+', 'N', difference.split(':')[0])}")
    return response["result"]


# ---------------------------------------------------------------------------
# Request builders
# ---------------------------------------------------------------------------

USD = {"id": "USD", "scale": 2}
JPY = {"id": "JPY", "scale": 0}
DOC_ACCOUNTS = {"control": "ar", "openingOffset": "opening"}
ASSET_ACCOUNTS = {"cost": "cost", "accumulated": "accum", "gain": "gain", "loss": "loss", "openingOffset": "opening"}


def docs(events, kind="receivables", unit=USD, **extra):
    return {"type": kind, "unit": unit, "accounts": dict(DOC_ACCOUNTS), "events": events, **extra}


def inventory(events, method="fifo", mode="halfAwayFromZero", unit=USD, **extra):
    return {"type": "inventory", "unit": unit, "method": method, "rounding": mode,
            "accounts": dict(DOC_ACCOUNTS, control="inv"), "events": events, **extra}


def assets(events, mode="halfAwayFromZero", unit=JPY, **extra):
    return {"type": "assets", "unit": unit, "rounding": mode, "accounts": dict(ASSET_ACCOUNTS),
            "events": events, **extra}


def inv_event(id, kind, item="w", **fields):
    return {"id": id, "kind": kind, "item": item, **{k: str(v) for k, v in fields.items()}}


def asset_open(id, item="a", amount=1000, residual=100, life=4, accumulated=300, periods=1):
    return {"id": id, "kind": "opening", "item": item, "amount": str(amount), "residual": str(residual),
            "life": life, "accumulated": str(accumulated), "periods": periods}


def asset_acquire(id, item="b", amount=100, residual=0, life=3, offset="cash"):
    return {"id": id, "kind": "acquire", "item": item, "amount": str(amount), "residual": str(residual),
            "life": life, "offset": offset}


def depreciate(id, item="a", periods=1, offset="expense"):
    return {"id": id, "kind": "depreciate", "item": item, "periods": periods, "offset": offset}


def dispose(id, item="a", proceeds=0, amount=None, offset="cash"):
    event = {"id": id, "kind": "dispose", "item": item, "proceeds": str(proceeds), "offset": offset}
    if amount is not None:
        event["amount"] = str(amount)
    return event


def doc_event(id, kind, party="p", document="d", amount=1000, offset=None, due=None):
    event = {"id": id, "kind": kind, "party": party, "document": document, "amount": str(amount)}
    if offset is not None:
        event["offset"] = offset
    if due is not None:
        event["dueDay"] = due
    return event


# ---------------------------------------------------------------------------
# Hand-checked fixed cases
# ---------------------------------------------------------------------------

def test_fixed_inventory(core):
    def events():
        return [inv_event("e1", "opening", quantity=3000000, amount=100),
                inv_event("e2", "issue", quantity=1000000, offset="cost-of-goods-sold"),
                inv_event("e3", "receipt", quantity=2000000, amount=200, offset="cash"),
                inv_event("e4", "issue", quantity=1000000, offset="cost-of-goods-sold"),
                inv_event("e5", "issue", quantity=1000000, offset="cost-of-goods-sold"),
                inv_event("e6", "issue", quantity=2000000, offset="cost-of-goods-sold")]

    for method, costs in (("fifo", ["33", "34", "33", "200"]), ("movingAverage", ["33", "67", "67", "133"])):
        register = inventory(events(), method=method, accounts={"control": "inventory", "openingOffset": "opening"})
        result = compare(core, register, method)
        issues = [m["amount"] for m in result["movements"] if m["kind"] == "issue"]
        assert issues == costs, (method, issues)
        row = next(r for r in result["ledger"]["rows"] if r["account"] == "inventory")
        assert (row["opening"], row["debit"], row["credit"], row["closing"]) == ("100", "200", "300", "0"), row
    # The FIFO example file is exactly this register.
    example = json.loads((ROOT / "examples/calculate-register.json").read_text(encoding="utf-8"))
    assert example["register"]["method"] == "fifo"
    compare(core, example["register"], "example")


def test_fixed_assets(core):
    register = assets([asset_open("o1", "A"), asset_acquire("q1", "B"),
                       depreciate("d1", "A", 1), depreciate("d2", "B", 1), depreciate("d3", "B", 1),
                       depreciate("d4", "B", 1),
                       dispose("s1", "A", proceeds=220, amount=400), dispose("s2", "A", proceeds=0)])
    result = compare(core, register, "assets")
    moves = {m["id"]: m for m in result["movements"]}
    assert [moves[i]["depreciation"] for i in ("d1", "d2", "d3", "d4")] == ["200", "33", "34", "33"]
    first = moves["s1"]
    assert (first["bookValue"], first["disposedAccumulated"], first["gainOrLoss"]) == ("300", "200", "20"), first
    last = moves["s2"]
    assert (last["bookValue"], last["disposedCost"], last["disposedAccumulated"], last["gainOrLoss"]) == (
        "0", "600", "300", "-300"), last


def test_zero_cost_inventory_issue(core):
    register = inventory([inv_event("receipt", "receipt", quantity=2, amount=1, offset="cash"),
                          inv_event("first", "issue", quantity=1, offset="cogs"),
                          inv_event("second", "issue", quantity=1, offset="cogs")])
    result = compare(core, register, "zero-cost FIFO issue")
    assert [(m["id"], m["amount"], m["balanceQuantity"]) for m in result["movements"]] == [
        ("receipt", "1", "2"), ("first", "1", "1"), ("second", "0", "0"),
    ]
    assert [e["id"] for e in result["entries"]] == ["receipt", "first"]
    stock = next(row for row in result["ledger"]["rows"] if row["account"] == "inv")
    assert (stock["debit"], stock["credit"], stock["closing"]) == ("1", "1", "0")


def test_zero_depreciation(core):
    register = assets([asset_acquire("acquisition", item="a", amount=100, residual=100), depreciate("period")])
    result = compare(core, register, "zero depreciation")
    assert [m["id"] for m in result["movements"]] == ["acquisition", "period"]
    movement = result["movements"][1]
    assert (movement["depreciation"], movement["elapsed"], movement["bookValue"]) == ("0", 1, "100")
    assert [e["id"] for e in result["entries"]] == ["acquisition"]
    assert {r["account"]: r["closing"] for r in result["ledger"]["rows"]} == {"cash": "-100", "cost": "100"}


def test_fixed_receivables(core):
    events = [doc_event("i1", "invoice", amount=10001, offset="sales", due=100),
              doc_event("p1", "payment", amount=2503, offset="cash")]
    result = compare(core, docs(events, unit=USD), "plain")
    assert result["movements"][-1]["balance"] == "7498"
    assert "overdueDays" not in json.dumps(result["balances"])
    overdue = compare(core, docs(events, asOfDay=110), "overdue")
    assert overdue["balances"][0]["documents"][0]["overdueDays"] == 10
    early = compare(core, docs(events, asOfDay=90), "early")
    assert early["balances"][0]["documents"][0]["overdueDays"] == 0
    matched = compare(core, docs(events, external=[{"account": "ar", "amount": "7500"}]), "external")
    rec = matched["reconciliation"][0]
    assert (rec["externalDifference"], rec["externalMatches"], rec["ledgerMatches"]) == ("2", False, True), rec
    exact = compare(core, docs(events, external=[{"account": "ar", "amount": "7498"}]), "external exact")
    assert exact["reconciliation"][0]["externalMatches"] is True
    payable = compare(core, docs(events, kind="payables", asOfDay=110,
                                 external=[{"account": "ar", "amount": "-7498"}]), "payables")
    assert payable["reconciliation"][0]["detail"] == "-7498"
    assert payable["reconciliation"][0]["externalMatches"] is True


def test_edge_cases(core):
    # Settlement down to zero removes the document; credit behaves like payment; openings accumulate.
    compare(core, docs([doc_event("o1", "opening", "p", "d1", 500, due=3), doc_event("o2", "opening", "p", "d2", 700),
                        doc_event("o3", "opening", "q", "d1", 40),
                        doc_event("c1", "credit", "p", "d1", 500, offset="sales"),
                        doc_event("p1", "payment", "q", "d1", 10, offset="cash")], asOfDay=10), "documents")
    # Rounding modes on a lot whose share is inexact, FIFO and moving average, several lots per issue.
    for mode in MODES:
        for method in ("fifo", "movingAverage"):
            compare(core, inventory([inv_event("a", "opening", quantity=3, amount=10),
                                     inv_event("b", "receipt", quantity=4, amount=17, offset="cash"),
                                     inv_event("c", "receipt", quantity=5, amount=0, offset="cash"),
                                     inv_event("d", "issue", quantity=1, offset="cogs"),
                                     inv_event("e", "issue", quantity=4, offset="cogs"),
                                     inv_event("f", "issue", quantity=7, offset="cogs"),
                                     inv_event("g", "receipt", item="x", quantity=2, amount=-0, offset="cash")],
                                    method=method, mode=mode), f"{method} {mode}")
    # Whole disposal with zero residual, a partial disposal with residual and clamp, and zero proceeds/gain.
    for mode in MODES:
        compare(core, assets([asset_open("o", "a", 1000, 100, 7, 300, 2), asset_acquire("q", "b", 777, 77, 5),
                              depreciate("d1", "a", 2), depreciate("d2", "b", 2),
                              dispose("s1", "a", 10, amount=333), depreciate("d3", "a", 1),
                              dispose("s2", "b", 500, amount=100), depreciate("d4", "b", 3),
                              dispose("s3", "a", 0, amount=1), dispose("s4", "b", 5), dispose("s5", "a", 9)],
                             mode=mode), f"assets {mode}")


# ---------------------------------------------------------------------------
# Randomized differential cases
# ---------------------------------------------------------------------------

def random_documents(rng, kind):
    parties = ["p1", "p2", "p3"]
    open_docs, events, counter = {}, [], 0
    register = {"type": kind, "unit": rng.choice([USD, JPY]), "accounts": dict(DOC_ACCOUNTS)}
    for _ in range(rng.randint(0, 5)):
        counter += 1
        key = (rng.choice(parties), f"o{counter}")
        amount = rng.randint(1, 100000)
        event = doc_event(f"e{len(events)}", "opening", key[0], key[1], amount, due=rng.choice([None, rng.randint(0, 400)]))
        events.append(event)
        open_docs[key] = amount
    for _ in range(rng.randint(3, 25)):
        choice = rng.random()
        live = [k for k, v in open_docs.items() if v > 0]
        if choice < 0.4 or not live:
            counter += 1
            key = (rng.choice(parties), f"i{counter}")
            amount = rng.randint(1, 100000)
            events.append(doc_event(f"e{len(events)}", "invoice", key[0], key[1], amount, rng.choice(["sales", "tax"]),
                                    due=rng.choice([None, rng.randint(0, 400)])))
            open_docs[key] = amount
        else:
            key = rng.choice(live)
            amount = open_docs[key] if rng.random() < 0.3 else rng.randint(1, open_docs[key])
            events.append(doc_event(f"e{len(events)}", rng.choice(["payment", "credit"]), key[0], key[1], amount,
                                    rng.choice(["cash", "bank"])))
            open_docs[key] -= amount
    register["events"] = events
    if rng.random() < 0.7:
        register["asOfDay"] = rng.randint(0, 450)
    return register


def add_external(rng, register, controls):
    detail = oracle(register)["reconciliation"]
    external = []
    for item in detail:
        if item["account"] in controls and rng.random() < 0.6:
            delta = rng.choice([0, 0, rng.randint(-50, 50)])
            external.append({"account": item["account"], "amount": str(int(item["detail"]) + delta)})
    if external:
        register["external"] = external


def random_inventory(rng):
    mode, method = rng.choice(MODES), rng.choice(["fifo", "movingAverage"])
    scale_factor = rng.choice([1, 1000000])
    items = ["i1", "i2"]
    stock, events = {i: 0 for i in items}, []

    def add(kind, item, quantity=None, amount=None, offset=None):
        event = {"id": f"e{len(events)}", "kind": kind, "item": item, "quantity": str(quantity)}
        if amount is not None:
            event["amount"] = str(amount)
        if offset is not None:
            event["offset"] = offset
        events.append(event)

    for item in items:
        if rng.random() < 0.6:
            quantity = rng.randint(1, 20) * scale_factor
            add("opening", item, quantity, rng.randint(0, 5000))
            stock[item] += quantity
    for _ in range(rng.randint(3, 25)):
        item = rng.choice(items)
        if stock[item] == 0 or rng.random() < 0.35:
            quantity = rng.randint(1, 20) * scale_factor
            add("receipt", item, quantity, rng.randint(0, 5000), rng.choice(["cash", "payable"]))
            stock[item] += quantity
        else:
            quantity = rng.randint(1, stock[item]) if rng.random() < 0.7 else stock[item]
            if scale_factor > 1 and rng.random() < 0.7:
                quantity = max(1, min(stock[item], quantity // scale_factor * scale_factor or 1))
            add("issue", item, quantity, offset="cogs")
            stock[item] -= quantity
    register = inventory(events, method=method, mode=mode, unit=rng.choice([USD, JPY]))
    return register


def random_assets(rng):
    mode = rng.choice(MODES)
    state, events = {}, []
    counter = 0

    def new_id():
        return f"e{len(events)}"

    for _ in range(rng.randint(0, 3)):
        counter += 1
        item, life = f"o{counter}", rng.randint(1, 30)
        gross = rng.randint(1, 20000)
        residual = rng.randint(0, gross) if rng.random() < 0.7 else 0
        periods = rng.randint(0, life)
        accumulated = 0 if periods == 0 else gross - residual if periods == life else rng.randint(0, gross - residual)
        events.append(asset_open(new_id(), item, gross, residual, life, accumulated, periods))
        state[item] = {"left": life - periods, "gross": gross, "life": life, "elapsed": periods}
    for _ in range(rng.randint(3, 20)):
        live = [i for i, s in state.items() if s["gross"] > 0]
        roll = rng.random()
        if roll < 0.25 or not live:
            counter += 1
            item, life = f"n{counter}", rng.randint(1, 30)
            gross = rng.randint(1, 20000)
            events.append(asset_acquire(new_id(), item, gross, rng.randint(0, gross) if rng.random() < 0.6 else 0,
                                        life, rng.choice(["cash", "payable"])))
            state[item] = {"left": life, "gross": gross, "life": life, "elapsed": 0}
        elif roll < 0.65:
            item = rng.choice(live)
            if state[item]["left"] == 0:
                continue
            periods = rng.randint(1, state[item]["left"]) if rng.random() < 0.7 else 1
            events.append(depreciate(new_id(), item, periods, rng.choice(["expense", "cos"])))
            state[item]["left"] -= periods
            state[item]["elapsed"] += periods
        else:
            item = rng.choice(live)
            gross = state[item]["gross"]
            cost = rng.randint(1, gross) if rng.random() < 0.7 else None
            proceeds = rng.choice([0, rng.randint(0, gross)])
            events.append(dispose(new_id(), item, proceeds, cost, rng.choice(["cash", "receivable"])))
            state[item]["gross"] = gross - (cost or gross)
            # A restart spreads the remaining depreciable amount over the remaining life.
    return assets(events, mode=mode, unit=rng.choice([USD, JPY]))


def test_random(core, rng, count=40):
    for index in range(count):
        for kind in ("receivables", "payables"):
            register = random_documents(rng, kind)
            add_external(rng, register, {"ar"})
            compare(core, register, f"{kind} #{index}")
        register = random_inventory(rng)
        add_external(rng, register, {"inv"})
        compare(core, register, f"inventory #{index}")
        register = random_assets(rng)
        add_external(rng, register, {"cost", "accum"})
        compare(core, register, f"assets #{index}")


# ---------------------------------------------------------------------------
# Rejections
# ---------------------------------------------------------------------------

def reject(core, register, code, event=None, raw=None):
    request = {"protocolVersion": 1, "operation": "calculateRegister", "register": register}
    response = core.submit(raw if raw is not None else json.dumps(request))
    try:
        expect_rejection(response, code)
        error = response["error"]
        assert event is None or error.partition(":")[2] == event, (event, response)
    except AssertionError:
        fail(f"expected {code}{':' + event if event else ''}, Core returned "
             f"{response.get('error', 'a successful result')!r}: {json.dumps(register)}",
             f"expected {code}, Core returned {str(response.get('error', 'success')).partition(':')[0]}")
    return response


def with_event(register, index, **changes):
    result = copy.deepcopy(register)
    for key, value in changes.items():
        if value is None:
            result["events"][index].pop(key, None)
        else:
            result["events"][index][key] = value
    return result


def test_rejections(core):
    doc_base = docs([doc_event("i1", "invoice", amount=1000, offset="sales")])
    for amount in ("0", "-5"):
        reject(core, with_event(doc_base, 0, amount=amount), "AMOUNT_NOT_POSITIVE", "i1")
    reject(core, docs([doc_event("i1", "invoice", offset="sales"), doc_event("i2", "invoice", offset="sales")]),
           "DUPLICATE_DOCUMENT", "i2")
    reject(core, docs([doc_event("o1", "opening"), doc_event("i2", "invoice", offset="sales")]),
           "DUPLICATE_DOCUMENT", "i2")
    reject(core, docs([doc_event("p1", "payment", offset="cash")]), "UNKNOWN_DOCUMENT", "p1")
    reject(core, docs([doc_event("i1", "invoice", offset="sales"),
                       doc_event("c1", "credit", document="other", offset="sales")]), "UNKNOWN_DOCUMENT", "c1")
    reject(core, docs([doc_event("i1", "invoice", offset="sales"), doc_event("p1", "payment", amount=1001, offset="cash")]),
           "SETTLEMENT_EXCEEDS_BALANCE", "p1")
    reject(core, docs([doc_event("i1", "invoice", offset="sales"), doc_event("p1", "payment", amount=600, offset="cash"),
                       doc_event("p2", "credit", amount=401, offset="cash")]), "SETTLEMENT_EXCEEDS_BALANCE", "p2")

    stock = [inv_event("o", "opening", quantity=5, amount=50)]
    base = inventory(stock + [inv_event("r1", "receipt", quantity=2, amount=10, offset="cash")])
    reject(core, with_event(base, 1, quantity="0"), "QUANTITY_NOT_POSITIVE", "r1")
    reject(core, with_event(base, 0, quantity="-1"), "QUANTITY_NOT_POSITIVE", "o")
    reject(core, with_event(base, 1, amount="-1"), "AMOUNT_NEGATIVE", "r1")
    for method in ("fifo", "movingAverage"):
        reject(core, inventory(stock + [inv_event("x1", "issue", quantity=5, offset="cogs"),
                                        inv_event("x2", "issue", quantity=1, offset="cogs")], method=method),
               "ISSUE_EXCEEDS_STOCK", "x2")
        reject(core, inventory(stock + [inv_event("x1", "issue", item="other", quantity=1, offset="cogs")],
                               method=method), "ISSUE_EXCEEDS_STOCK", "x1")

    a = assets([asset_open("o1", "a")])
    reject(core, assets([asset_open("o1", "a"), asset_acquire("q1", "a")]), "DUPLICATE_ASSET", "q1")
    reject(core, assets([asset_acquire("q1", "a"), asset_acquire("q2", "a")]), "DUPLICATE_ASSET", "q2")
    reject(core, assets([depreciate("d1", "ghost")]), "UNKNOWN_ASSET", "d1")
    reject(core, assets([dispose("s1", "ghost")]), "UNKNOWN_ASSET", "s1")
    for follow in (depreciate("d2", "a"), dispose("s2", "a")):
        reject(core, assets([asset_open("o1", "a"), dispose("s1", "a"), follow]), "UNKNOWN_ASSET", follow["id"])
    reject(core, assets([asset_acquire("q1", "a", 100, 0, 1), dispose("s1", "a", amount=100), depreciate("d2", "a")]),
           "UNKNOWN_ASSET", "d2")
    reject(core, with_event(a, 0, residual="-1"), "RESIDUAL_NEGATIVE", "o1")
    reject(core, assets([asset_acquire("q1", residual=-1)]), "RESIDUAL_NEGATIVE", "q1")
    reject(core, with_event(a, 0, accumulated="-1"), "ACCUMULATED_NEGATIVE", "o1")
    reject(core, with_event(a, 0, residual="1001", accumulated="0", periods=0), "RESIDUAL_EXCEEDS_GROSS", "o1")
    reject(core, assets([asset_acquire("q1", amount=100, residual=101)]), "RESIDUAL_EXCEEDS_GROSS", "q1")
    for life in (0, 1201):
        reject(core, with_event(a, 0, life=life, periods=0, accumulated="0"), "LIFE_RANGE", "o1")
        reject(core, assets([asset_acquire("q1", life=life)]), "LIFE_RANGE", "q1")
    reject(core, with_event(a, 0, life=1200, periods=1201), "ELAPSED_RANGE", "o1")
    for periods in (0, 1201):
        reject(core, assets([asset_open("o1", "a"), depreciate("d1", "a", periods)]), "PERIODS_RANGE", "d1")
    reject(core, with_event(a, 0, accumulated="901"), "OPENING_DEPRECIATION", "o1")
    reject(core, with_event(a, 0, periods=0, accumulated="1"), "OPENING_DEPRECIATION", "o1")
    reject(core, with_event(a, 0, periods=4, accumulated="899"), "OPENING_DEPRECIATION", "o1")
    reject(core, assets([asset_open("o1", "a"), depreciate("d1", "a", 4)]), "DEPRECIATION_EXCEEDS_LIFE", "d1")
    reject(core, assets([asset_open("o1", "a"), depreciate("d1", "a", 2), depreciate("d2", "a", 2)]),
           "DEPRECIATION_EXCEEDS_LIFE", "d2")
    reject(core, assets([asset_open("o1", "a"), dispose("s1", "a", amount=1001)]), "DISPOSAL_EXCEEDS_COST", "s1")
    for cost in (0, -5):
        reject(core, assets([asset_open("o1", "a"), dispose("s1", "a", amount=cost)]), "AMOUNT_NOT_POSITIVE", "s1")
    # Negative lives and periods reach the range rules with the event id.
    reject(core, with_event(a, 0, life=-1), "LIFE_RANGE", "o1")
    reject(core, with_event(a, 0, periods=-1), "ELAPSED_RANGE", "o1")
    for periods in (0, -1):
        reject(core, assets([asset_open("o1", "a"), depreciate("d1", "a", periods)]), "PERIODS_RANGE", "d1")
    reject(core, assets([asset_open("o1", "a"), dispose("s1", "a", amount=400), dispose("s2", "a", amount=601)]),
           "DISPOSAL_EXCEEDS_COST", "s2")
    reject(core, assets([asset_open("o1", "a"), dispose("s1", "a", proceeds=-1)]), "PROCEEDS_NEGATIVE", "s1")

    # Event shapes.
    reject(core, with_event(doc_base, 0, offset=None), "EVENT_FIELDS", "i1")
    reject(core, docs([doc_event("p1", "payment", offset="cash", due=4)]), "EVENT_FIELDS", "p1")
    reject(core, docs([doc_event("o1", "opening", offset="cash")]), "EVENT_FIELDS", "o1")
    reject(core, with_event(base, 2 - 1, offset=None), "EVENT_FIELDS", "r1")
    reject(core, inventory(stock + [inv_event("x", "issue", quantity=1, amount=3, offset="cogs")]), "EVENT_FIELDS", "x")
    reject(core, with_event(a, 0, extra="1"), "EVENT_FIELDS", "o1")
    reject(core, with_event(a, 0, residual=None), "EVENT_FIELDS", "o1")
    reject(core, assets([asset_acquire("q1", "a"), dispose("s1", "a", amount=1) | {"surprise": 1}]), "EVENT_FIELDS", "s1")
    reject(core, with_event(doc_base, 0, kind="settle"), "EVENT_KIND", "i1")
    reject(core, inventory([inv_event("x", "invoice", quantity=1)]), "EVENT_KIND", "x")
    reject(core, assets([dict(asset_open("x"), kind="receipt")]), "EVENT_KIND", "x")

    # Accounts and external balances.
    reject(core, with_event(doc_base, 0, offset="ar"), "OFFSET_ACCOUNT", "i1")
    reject(core, with_event(doc_base, 0, offset="opening"), "OFFSET_ACCOUNT", "i1")
    reject(core, inventory([inv_event("r", "receipt", quantity=1, amount=1, offset="inv")]), "OFFSET_ACCOUNT", "r")
    reject(core, inventory([inv_event("x", "issue", quantity=1, offset="opening")]), "OFFSET_ACCOUNT", "x")
    for name in ASSET_ACCOUNTS:
        reject(core, assets([asset_acquire("q1", offset=ASSET_ACCOUNTS[name])]), "OFFSET_ACCOUNT", "q1")
    reject(core, dict(doc_base, accounts={"control": "ar", "openingOffset": "ar"}), "REGISTER_ACCOUNTS")
    reject(core, dict(a, accounts=dict(ASSET_ACCOUNTS, gain="loss")), "REGISTER_ACCOUNTS")
    reject(core, dict(a, accounts=dict(ASSET_ACCOUNTS, cost="accum")), "REGISTER_ACCOUNTS")
    reject(core, dict(base, accounts={"control": "inv", "openingOffset": "inv"}), "REGISTER_ACCOUNTS")
    reject(core, dict(doc_base, external=[{"account": "opening", "amount": "0"}]), "EXTERNAL_ACCOUNT")
    reject(core, dict(doc_base, external=[{"account": "nowhere", "amount": "0"}]), "EXTERNAL_ACCOUNT")
    reject(core, dict(doc_base, external=[{"account": "ar", "amount": "0"}, {"account": "ar", "amount": "1"}]),
           "EXTERNAL_ACCOUNT")
    reject(core, dict(a, external=[{"account": "gain", "amount": "0"}]), "EXTERNAL_ACCOUNT")
    reject(core, dict(a, external=[{"account": "cost", "amount": "0"}, {"account": "cost", "amount": "0"}]),
           "EXTERNAL_ACCOUNT")

    # Register-level properties.
    reject(core, dict(doc_base, type="ledger"), "REGISTER_TYPE")
    reject(core, dict(base, method="lifo"), "COST_METHOD")
    reject(core, dict(base, rounding="halfEven"), "ROUNDING_MODE")
    reject(core, dict(a, rounding="nearest"), "ROUNDING_MODE")
    for register in (dict(doc_base, surprise=1), dict(base, asOfDay=1), dict(a, method="fifo"), dict(a, asOfDay=1),
                     dict(doc_base, rounding="floor"), {k: v for k, v in doc_base.items() if k != "events"},
                     dict(doc_base, accounts={"control": "ar"}),
                     dict(doc_base, accounts=dict(DOC_ACCOUNTS, extra="x")),
                     dict(doc_base, external=[{"account": "ar"}]),
                     dict(doc_base, external=[{"account": "ar", "amount": "0", "extra": 1}])):
        reject(core, register, "FIELDS")
    reject(core, with_event(doc_base, 0, amount="1" * 65), "REGISTER_AMOUNT", None)
    reject(core, dict(doc_base, external=[{"account": "ar", "amount": "1" * 65}]), "REGISTER_AMOUNT")
    reject(core, with_event(base, 0, quantity="1" * 65), "REGISTER_AMOUNT")
    reject(core, with_event(a, 0, accumulated="1" * 65), "REGISTER_AMOUNT")
    ok = compare(core, with_event(doc_base, 0, amount="1" * 64), "64 digits")
    assert ok["movements"][0]["amount"] == "1" * 64
    many = docs([doc_event(f"e{i}", "opening", document=f"d{i}", amount=1) for i in range(1001)])
    reject(core, many, "LIMIT")
    compare(core, docs([doc_event(f"e{i}", "opening", document=f"d{i}", amount=1) for i in range(1000)]), "1000 events")
    raw = json.dumps({"protocolVersion": 1, "operation": "calculateRegister", "register": doc_base}).replace(
        '"kind": "invoice"', '"kind": "invoice", "amount": "5"', 1)
    assert raw.count('"amount"') == 2
    reject(core, doc_base, "DUPLICATE_PROPERTY", "amount", raw=raw)
    spelled = json.dumps({"protocolVersion": 1, "operation": "calculateRegister", "register": doc_base}).replace(
        '"kind": "invoice"', '"kind": "invoice", "\\u0061mount": "5"', 1)
    reject(core, doc_base, "DUPLICATE_PROPERTY", "amount", raw=spelled)
    reject(core, doc_base, "FIELDS", raw=json.dumps({"protocolVersion": 1, "operation": "calculateRegister",
                                                      "register": doc_base, "input": {}}))


def test_event_identity(core):
    """Event ids are unique within a register, and a parse error names its event."""
    same = docs([{"id": "a", "kind": "opening", "party": "p", "document": "d1", "amount": "100"},
                 {"id": "a", "kind": "invoice", "party": "p", "document": "d2", "amount": "50", "offset": "sales"}])
    reject(core, same, "DUPLICATE_EVENT_ID", "a")
    opening = {"id": "o1", "kind": "opening", "item": "a", "amount": "100", "residual": "0", "accumulated": "0", "periods": 0}
    for register, code, event_id in (
        (docs([{"id": "i1", "kind": "invoice", "party": "p", "document": "d", "amount": "9" * 65, "offset": "sales"}]),
         "REGISTER_AMOUNT", "i1"),
        (assets([dict(opening, life=5000000)]), "PERIODS", "o1"),
        (assets([dict(opening, life=1.5)]), "PERIODS", "o1"),
    ):
        response = reject(core, register, code)
        assert response["error"].split(":")[1] == event_id, response


def test_opening_order(core):
    """Openings are the balances at the start of the period, so they come before every event of another kind."""
    opening = inv_event("o", "opening", quantity=1, amount=10)
    receipt = inv_event("r", "receipt", quantity=1, amount=100, offset="cash")
    issue = inv_event("i", "issue", quantity=1, offset="cogs")
    for method, cost in (("fifo", "10"), ("movingAverage", "55")):
        result = compare(core, inventory([opening, receipt, issue], method=method), f"{method} opening first")
        assert result is None or result["movements"][2]["amount"] == cost, (method, result)
        # A later opening would be valued as newer stock, and the reconciliation would still match.
        for events in ([receipt, opening, issue], [receipt, issue, opening], [issue, opening]):
            reject(core, inventory(events, method=method), "OPENING_ORDER", "o")
    for kind in ("receivables", "payables"):
        reject(core, docs([doc_event("i1", "invoice", document="d1", offset="sales"),
                           doc_event("o1", "opening", document="d2")], kind=kind), "OPENING_ORDER", "o1")
    reject(core, assets([asset_acquire("q1"), asset_open("o1"), asset_open("o2", item="c")]), "OPENING_ORDER", "o1")
    compare(core, assets([asset_open("o1"), asset_open("o2", item="c"), asset_acquire("q1")]), "openings first")


def test_invalid_opening_balances(core):
    stock = inv_event("o", "opening", quantity=1, amount=-1)
    cases = [
        (inventory([stock], method="fifo"), "AMOUNT_NEGATIVE"),
        (inventory([stock], method="movingAverage"), "AMOUNT_NEGATIVE"),
        (assets([asset_open("o", life=4, periods=5, accumulated=900)]), "OPENING_DEPRECIATION"),
    ]
    for register, code in cases:
        reject(core, register, code, "o")
        try:
            oracle(register)
        except Reject as error:
            assert (error.code, error.event) == (code, "o"), error
        else:
            fail(f"Oracle accepted {register['type']} opening expected to fail with {code}:o",
                 f"oracle accepted {register['type']} opening")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", default=DEFAULT_BINARY)
    core = CoreProcess(parser.parse_args().binary)
    test_fixed_inventory(core)
    test_fixed_assets(core)
    test_zero_cost_inventory_issue(core)
    test_zero_depreciation(core)
    test_fixed_receivables(core)
    test_edge_cases(core)
    test_random(core, random.Random(20250601))
    test_rejections(core)
    test_event_identity(core)
    test_opening_order(core)
    test_invalid_opening_balances(core)
    if FAILURES:
        categories = {}
        for category, message in FAILURES:
            categories.setdefault(category, []).append(message)
        print(f"{len(FAILURES)} register checks in {len(categories)} categories disagree with docs/SPEC.md section 11:")
        for category, messages in categories.items():
            print(f" - {category} ({len(messages)}x); first: {messages[0][:700]}")
        raise SystemExit(1)
    print(f"Register tests passed with {core.calls} Core calls.")


if __name__ == "__main__":
    main()
