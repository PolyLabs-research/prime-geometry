"""Check first_scan.cpp, including the m²/60 version of the prime criterion."""

import csv
import sys
from array import array
from math import log, prod
from pathlib import Path

from divisor_periods import primes_through
from dyadic_checks import (
    CHECK, LAST, SCALE, check_log_constants, direct_errors, maximum, prime_errors,
)
from strip_checks import errors

TABLE = Path(__file__).with_name("first-pair.csv")
SOURCES = ("staircase", "primes", "theta")


def theta_errors(limit):
    """Single prime sum with compensated summation."""
    e = array("d", [0.0]) * (limit+1)
    for p in primes_through(limit):
        e[p] = log(p)
    total = carry = 0.0
    for j, value in enumerate(e):
        x = value - carry
        new = total + x
        carry = (new-total) - x
        total = new
        e[j] = new-j
    return e


def direct(source, limit):
    if source != "theta":
        return direct_errors(source, limit)
    primes = list(primes_through(limit))
    return [log(prod(p for p in primes if p <= j)) - j for j in range(limit+1)]


def prime_criterion(m, lo, hi, left, right):
    """Restore the linear correction, normalize by m log² m, round outwards.

    The inputs enclose 10^9 times the tilted contrast / (m log m) and
    10^9 times log m. Both divisions in the formula have positive divisors.
    """
    n = m*m
    delta = 60*(3*(n//4)-2*(n//5)-n//3) - n
    assert -45 <= delta <= 116
    # In billionths, combine the normalized contrast divided by log m
    # with delta/(60*m*log² m). Bound the two terms independently.
    low = (lo*SCALE//(left if lo < 0 else right)
           + delta*SCALE**3//(60*m*(left if delta < 0 else right)**2))
    high = (-((-hi)*SCALE//(right if hi < 0 else left))
            - ((-delta)*SCALE**3//(60*m*(right if delta < 0 else left)**2)))
    return low, high


def verify_values(e, m, readings):
    a, b, c = (m*m//d for d in (5, 4, 3))
    x, y = e[b]-e[a], e[c]-e[b]
    values = [(x-y)/(m*log(m)), (2*x-y)/(m*log(m))]
    if len(readings) == 3:
        raw = 2*x-y + (3*b-2*a-c) - m*m/60
        values.append(raw/(m*log(m)**2))
    for v, (lo, hi) in zip(values, readings, strict=True):
        assert lo/SCALE-1e-12 <= v <= hi/SCALE+1e-12, (m, v, lo, hi)


def read_source(rows, source):
    short = direct(source, 32**2//3)
    e = {"staircase": errors, "primes": prime_errors, "theta": theta_errors}[source](CHECK**2//3)
    series = {"equal": [], "tilted": []}
    if source == "theta":
        series["intervals"] = []
    for m in range(2, LAST+1):
        label, *items = next(rows)
        index, a, b, c, d, left, right = map(int, items)
        assert label == source and index == m and 0 < left <= SCALE*log(m) <= right
        readings = [(a, b), (c, d)]
        if source == "theta":
            readings.append(prime_criterion(m, c, d, left, right))
        for key, (lo, hi) in zip(series, readings, strict=True):
            assert lo <= hi
            series[key].append((m, max(0, lo, -hi), max(-lo, hi)))
        if m <= 32:
            verify_values(short, m, readings)
        if m <= CHECK:
            verify_values(e, m, readings)
    for key, values in series.items():
        for start in ((2, 4, 1024) if key == "intervals" else (4, 1024)):
            m, lo, hi = maximum([r for r in values if r[0] >= start])
            print(f"{source:10} {key:10} from {start:4}   m={m:5}   [{lo/SCALE:.9f}, {hi/SCALE:.9f}]")
            yield source, key, start, LAST, m, lo, hi


def check(path):
    check_log_constants()
    with open(path, newline="") as f:
        rows = csv.reader(f)
        assert next(rows) == ["source", "m", "equal_lo", "equal_hi", "tilted_lo", "tilted_hi",
                              "log_lo", "log_hi"]
        peaks = [peak for source in SOURCES for peak in read_source(rows, source)]
        assert next(rows, None) is None
    with TABLE.open("w", newline="") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["source", "test", "start_m", "end_m", "max_abs_at_m",
                      "abs_lo_billionths", "abs_hi_billionths"])
        out.writerows(peaks)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check(sys.argv[1])
