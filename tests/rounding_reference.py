"""Exact Fraction rounding for the executable tests, based on SPEC section 9."""
from fractions import Fraction
from math import ceil, floor


MODES = ("floor", "ceiling", "towardZero", "awayFromZero", "halfAwayFromZero")


def round_fraction(value, mode, scale=0):
    target = value * 10 ** scale
    if mode == "floor":
        return floor(target)
    if mode == "ceiling":
        return ceil(target)
    if mode == "towardZero":
        return int(target)
    sign = -1 if target < 0 else 1
    if mode == "awayFromZero":
        return sign * ceil(abs(target))
    if mode == "halfAwayFromZero":
        return sign * floor(abs(target) + Fraction(1, 2))
    raise AssertionError(mode)
