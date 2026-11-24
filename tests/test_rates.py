#!/usr/bin/env python3
"""Compare the native rate operations with an independent exact Fraction model."""
from fractions import Fraction
from itertools import product
from math import ceil, floor

from core_process import CoreProcess, expect_rejection, expect_verdict


MODES = ("floor", "ceiling", "towardZero", "awayFromZero", "halfAwayFromZero")


def rate_input(amount, source_scale, numerator, denominator, mode, scale):
    return {
        "amount": str(amount),
        "sourceScale": source_scale,
        "numerator": str(numerator),
        "denominator": str(denominator),
        "rounding": {"mode": mode, "scale": scale},
    }


def reference(data):
    numerator = int(data["amount"]) * int(data["numerator"])
    denominator = int(data["denominator"]) * 10 ** data["sourceScale"]
    scale = data["rounding"]["scale"]
    target = Fraction(numerator * 10 ** scale, denominator)
    sign = -1 if target < 0 else 1
    rounded = {
        "floor": floor(target),
        "ceiling": ceil(target),
        "towardZero": int(target),
        "awayFromZero": sign * ceil(abs(target)),
        "halfAwayFromZero": sign * floor(abs(target) + Fraction(1, 2)),
    }[data["rounding"]["mode"]]
    return {
        "amount": str(rounded), "scale": scale,
        "exactNumerator": str(numerator), "exactDenominator": str(denominator),
    }


def compare(core, data):
    expected = reference(data)
    response = core.request("calculateRate", data)
    assert response["ok"] and response["result"] == expected, (data, expected, response)
    expect_verdict(core.request("checkRate", data, expected), valid=True, errors=[])
    return expected


def test_modes_and_scales(core):
    amounts = (-19, -15, -11, -10, -1, 0, 1, 10, 11, 15, 19)
    for amount, mode in product(amounts, MODES):
        compare(core, rate_input(amount, 0, 1, 10, mode, 0))
    for amount, mode, scale in product((-1234565, 1234565), MODES, (0, 4, 18)):
        compare(core, rate_input(amount, 4, 1, 10, mode, scale))
    compare(core, rate_input(10**120 + 5, 0, -1, 10, "halfAwayFromZero", 4))
    compare(core, rate_input(12320, 0, 0, 3, "floor", 4))
    direct = compare(core, rate_input(1249995, 4, 1, 10, "halfAwayFromZero", 0))
    intermediate = compare(core, rate_input(1249995, 4, 1, 10, "halfAwayFromZero", 4))
    assert (direct["amount"], intermediate["amount"]) == ("12", "125000")


def test_rejection_and_mismatch(core):
    data = rate_input(12320, 0, 212345, 10000000, "halfAwayFromZero", 4)
    expected = compare(core, data)
    assert expected == {
        "amount": "2616090", "scale": 4,
        "exactNumerator": "2616090400", "exactDenominator": "10000000",
    }
    for field, incorrect in (("amount", "2616091"), ("scale", 5),
                             ("exactNumerator", "26160904"), ("exactDenominator", "100000")):
        candidate = dict(expected, **{field: incorrect})
        expect_verdict(core.request("checkRate", data, candidate), valid=False, errors=["RATE_MISMATCH"])
    # Any positive-denominator representation of the exact fraction is accepted.
    for numerator, denominator in (("3270113", "12500"), ("130804520", "500000"), ("26160904000", "100000000")):
        equivalent = dict(expected, exactNumerator=numerator, exactDenominator=denominator)
        expect_verdict(core.request("checkRate", data, equivalent), valid=True)
    different = dict(expected, exactNumerator="3270113", exactDenominator="12501")
    expect_verdict(core.request("checkRate", data, different), valid=False, errors=["RATE_MISMATCH"])
    negative = rate_input(-1050, 2, -2, 3, "halfAwayFromZero", 1)
    reduced = dict(compare(core, negative), exactNumerator="7", exactDenominator="1")
    expect_verdict(core.request("checkRate", negative, reduced), valid=True)
    expect_rejection(core.request("checkRate", negative, dict(reduced, exactNumerator="-7", exactDenominator="-1")),
                     "RATE_DENOMINATOR")
    expect_rejection(core.request("checkRate", data, dict(expected, extra=True)), "FIELDS")
    expect_rejection(core.request("checkRate", data, dict(expected, exactDenominator="0")), "RATE_DENOMINATOR")
    missing = {name: value for name, value in expected.items() if name != "scale"}
    expect_rejection(core.request("checkRate", data, missing), "FIELDS")
    for denominator in ("0", "-1"):
        invalid = dict(data, denominator=denominator)
        expect_rejection(core.request("calculateRate", invalid), "RATE_DENOMINATOR")
        expect_rejection(core.request("checkRate", invalid, expected), "RATE_DENOMINATOR")
    for field, value, code in (
        ("amount", "-0", "AMOUNT"), ("numerator", "02", "AMOUNT"),
        ("sourceScale", 19, "RATE_SCALE"), ("sourceScale", 1.5, "RATE_SCALE"),
        ("rounding", {"mode": "unknown", "scale": 4}, "ROUNDING_MODE"),
        ("rounding", {"mode": "floor", "scale": -1}, "RATE_SCALE"),
        ("amount", "9" * 1024, "LIMIT_RESULT"),
        ("denominator", "9" * 1024, "LIMIT_RESULT"),
    ):
        candidate = dict(data, **{field: value})
        if field == "denominator":
            candidate["sourceScale"] = 1
        expect_rejection(core.request("calculateRate", candidate), code)


def main():
    core = CoreProcess()
    test_modes_and_scales(core)
    test_rejection_and_mismatch(core)
    print(f"Rate calculation and checker tests passed with {core.calls} Core calls.")


if __name__ == "__main__":
    main()
