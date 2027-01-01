"""Check the complete output of dyadic_scan.cpp and record its block maxima."""

import csv
import sys
from array import array
from collections import defaultdict
from fractions import Fraction
from math import fsum, isqrt, log, prod
from pathlib import Path

from divisor_periods import primes_through
from periods import staircase_period
from strip_checks import errors, pair

SCALE = 10**9
LAST = 16384
CHECK = 2048
TABLE = Path(__file__).with_name("dyadic-blocks.csv")


def check_log_constants():
    """Verify the rational bounds used for the logarithm in the C++ scan."""
    partial = sum(Fraction(2*SCALE, j*3**j) for j in range(1, 25, 2))
    tail = Fraction(2*SCALE, 25*3**25) * Fraction(9, 8)
    assert Fraction(69314718055, 100) < partial < Fraction(69314718056, 100)
    assert tail < Fraction(1, 1000)
    assert 27 + 2*12*(Fraction(9, 8)+1) + tail < 100


def cross_check(e, m, start, lo, hi):
    """Independent floating-point check, separate from the integer enclosures."""
    n = m*m
    indices = range(start, min(2*start, m//4+1))
    value = fsum(r*pair(e, n, r)**2 for r in indices) / (m*log(m))**2
    assert lo/SCALE-1e-12 <= value <= hi/SCALE+1e-12, (m, start, value, lo, hi)


def prime_errors(limit):
    """Evaluate theta(j) + theta(2j) - 3j from a single table of theta."""
    theta = array("d", [0.0]) * (2*limit+1)
    for p in primes_through(2*limit):
        theta[p] = log(p)
    total = carry = 0.0
    for j, term in enumerate(theta):
        x = term - carry
        new = total + x
        carry = (new-total) - x
        total = new
        theta[j] = total
    return array("d", (theta[j] + theta[2*j] - 3*j for j in range(limit+1)))


def direct_errors(source, limit):
    if source == "staircase":
        return [log(staircase_period(j)) - 3*j for j in range(limit+1)]
    primes = [p for p in range(2, 2*limit+1)
              if all(p % k for k in range(2, isqrt(p)+1))]

    def theta(k):
        return log(prod(p for p in primes if p <= k))

    return [theta(j) + theta(2*j) - 3*j for j in range(limit+1)]


def read_blocks(rows, source):
    direct = direct_errors(source, 32**2//3)
    e = (errors if source == "staircase" else prime_errors)(CHECK**2//3)
    groups = defaultdict(list)
    for m in range(4, LAST+1):
        for i in range((m//4).bit_length()):
            start = 1 << i
            label, *values = next(rows)
            assert label == source
            a, b, early, lo, hi = map(int, values)
            assert (a, b) == (m, start) and 0 <= lo <= hi
            assert early == int(start*log(m)**2 < m)
            if m <= 32:
                cross_check(direct, m, start, lo, hi)
            if m <= CHECK:
                cross_check(e, m, start, lo, hi)
            groups["all", start].append((m, lo, hi))
            if early:
                groups["early", start].append((m, lo, hi))
    return groups


def maximum(rows):
    """Return a witness only when its interval excludes every competitor."""
    m, lo, hi = max(rows, key=lambda item: item[1])
    assert all(j == m or upper < lo for j, _, upper in rows)
    return m, lo, hi


def summarize(groups, source):
    for kind, expected in [("all", 180241), ("early", 112621)]:
        rows = [(m, r, lo, hi) for (label, r), group in groups.items()
                if label == kind for m, lo, hi in group]
        m, r, lo, hi = max(rows, key=lambda item: item[2])
        assert all((j, k) == (m, r) or upper < lo for j, k, _, upper in rows)
        assert len(rows) == expected
        print(f"{source}  {kind}  {len(rows):,} blocks  maximum at m={m}, R={r}"
              f" in [{lo/SCALE:.9f}, {hi/SCALE:.9f}]")
    return [(source, kind, start, len(values), *maximum(values))
            for (kind, start), values in sorted(groups.items())]


def check(path):
    check_log_constants()
    result = []
    with open(path, newline="") as data:
        rows = csv.reader(data)
        assert next(rows) == ["source", "m", "R", "early", "lo", "hi"]
        for source in ("staircase", "primes"):
            result.extend(summarize(read_blocks(rows, source), source))
        assert next(rows, None) is None
    with TABLE.open("w", newline="") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["source", "blocks", "R", "count", "max_at_m", "lo_billionths", "hi_billionths"])
        out.writerows(result)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check(sys.argv[1])
