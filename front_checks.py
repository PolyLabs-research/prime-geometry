"""Check two first occurrences of the constant-weight interval in FrontBand.lean.

g++ -std=c++17 -O3 -Wall -Wextra -ftrapv front_scan.cpp -o /tmp/front-scan
/tmp/front-scan > /tmp/front.csv
python3 front_checks.py /tmp/front.csv

The examples are the first m >= 2 with a*e <= (a+1)*d in the shifted
first group and absolute weight at least 1 and 32 respectively. Row limits
are inclusive. The theta, error, signed and absolute costs and ratios are
in billionths. Use arbitrary-precision integers for the absolute costs.
Ratios divide by m log² m. Pass --write to regenerate the CSV.
"""

import argparse
import csv
from fractions import Fraction
from itertools import compress
from math import fsum, isqrt, log
from pathlib import Path

from divisor_periods import primes_through
from dyadic_checks import SCALE, check_log_constants
from interval_overlap import depth, row_weights
from neighbour_checks import table
from shift_checks import signed_ratio

RAW = 'm,a,k,p,r,d,e,b_d,b_e,w,first,last,primes,log_lo,theta_lo,theta_hi'
OUT = ('threshold,m,a,k,p,r,d,e,b_d,b_e,w,weight,first,last,rows,primes,'
       'theta_lo,theta_hi,error_lo,error_hi,signed_lo,signed_hi,absolute_lo,absolute_hi,'
       'signed_ratio_lo,signed_ratio_hi,absolute_ratio_lo,absolute_ratio_hi')


def check_constants():
    check_log_constants()
    unit = 10**15
    partial = sum(Fraction(2*unit, j*3**j) for j in range(1, 37, 2))
    tail = Fraction(2*unit, 37*3**37)*Fraction(9, 8)
    assert 693147180559945 < partial < partial+tail < 693147180559946
    assert tail < 1 and 37 + 2*18*(Fraction(9, 8)+1) + tail < 120


def ceil_exp(n):
    """Bracket exp(n) by a Taylor sum and a geometric bound on the tail."""
    if n == 0:
        return 1
    assert 1 <= n <= 19
    total = term = Fraction(1)
    for j in range(1, 101):
        term *= Fraction(n, j)
        total += term
    tail = term*Fraction(n, 101)/(1-Fraction(n, 102))
    bound = int(total)+1
    assert bound-1 < total < total+tail < bound
    return bound


def first_hits():
    """Visit every possible (level, depth) through the last selected example."""
    thresholds = [1, 32]
    for level in range(1, 20):
        low, high = max(2, ceil_exp(level-1)), ceil_exp(level)-1
        a, k = 15*level, 5*level-1
        w = row_weights(k, 2*a)
        if not w[a]:
            continue
        # At fixed level p is nondecreasing. To reach depth r and shift
        # the group, p must reach both ar and a+1. This needs k³ >= target
        # and m >= ceil(target²/k). Each depth thus needs just one test.
        for r in range(1, min(k**3, isqrt(k*high))//a+1):
            target = max(a*r, a+1)
            if target > k**3:
                continue
            m = max(low, (target**2+k-1)//k)
            p = min(k**3, isqrt(k*m))
            if m > high or p//a != r:
                continue
            assert p > a and (m == low or min(k**3, isqrt(k*(m-1))) < target)
            _, b = depth(r, 2*r+1)
            d, e, *_ = [j for j in range(r+1, len(b)) if b[j]]
            weight = -b[d]*w[a]
            if a*e > (a+1)*d or abs(weight) < thresholds[0]:
                continue
            # Check retention, completeness and every quotient before e enters.
            assert 2*a <= m and a*k*k < m*sum(map(abs, depth(k, k)[0]))
            for t in range(a*d, a*e):
                assert weight == -sum(b[j]*w[t//j] for j in range(r+1, t//a+1))
            first, last = m*m//(a*e)+1, m*m//(a*d)
            assert first <= last
            while thresholds and abs(weight) >= thresholds[0]:
                yield thresholds.pop(0), (m, a, k, p, r, d, e, b[d], b[e], w[a], first, last)
            if not thresholds:
                return
    raise AssertionError('Missing example')


def prime_logs(first, last):
    """Independent odd-only block sieve. Floating logs are a cross-check."""
    root = isqrt(last)
    assert first > root >= 2
    primes = list(primes_through(root))[1:]
    block = 1 << 24
    for low in range(first | 1, last+1, block):
        odds = range(low, min(low+block, last+1), 2)
        size = len(odds)
        keep = bytearray([1])*size
        for q in primes:
            start = (-low * ((q+1)//2)) % q  # low + 2*start is divisible by q
            keep[start::q] = bytes((size+q-1-start)//q)
        yield keep.count(1), fsum(map(log, compress(odds, keep)))


def check(stream):
    check_constants()
    data = csv.reader(stream)
    assert next(data) == RAW.split(',')
    for threshold, expected in first_hits():
        *params, count, lg, lo, hi = map(int, next(data))
        assert tuple(params) == expected
        m, a, k, p, r, d, e, bd, be, w, first, last = params
        assert lg//SCALE == (lg+100)//SCALE == a//15-1
        width = last-first+1
        assert 0 <= hi-lo <= (count*120+10**6-1)//10**6+1
        counts, logs = zip(*prime_logs(first, last))
        assert sum(counts) == count and lo/SCALE <= fsum(logs) <= hi/SCALE
        error = lo-width*SCALE, hi-width*SCALE
        weight = -bd*w
        signed = sorted(weight*x for x in error)
        # Every prime log exceeds 1 here. The nonprime rows contribute
        # +1 each to the rowwise cost, instead of -1 to the signed error.
        absolute = [abs(weight)*(x+2*(width-count)*SCALE) for x in error]
        yield (threshold, m, a, k, p, r, d, e, bd, be, w, weight, first, last, width, count,
               lo, hi, *error, *signed, *absolute,
               *signed_ratio(*signed, m, lg), *signed_ratio(*absolute, m, lg))
    assert next(data, None) is None


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scan', type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    with args.scan.open() as stream:
        results = list(check(stream))
    table('front-examples.csv', OUT, results, args.write)
    print(OUT)
    for result in results:
        print(*result, sep=',')
