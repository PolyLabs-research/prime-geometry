"""Check the selected shifts with integer enclosures and reproduce shift-examples.csv.

g++ -std=c++17 -O3 -Wall -Wextra -ftrapv shift_scan.cpp -o /tmp/shift-scan
/tmp/shift-scan > /tmp/shift.csv
python3 shift_checks.py /tmp/shift.csv

Pass --write to regenerate the table. Optionally add --neighbours /tmp/neighbours.csv
for a second check against the 131,072 neighbour_scan.cpp output. All signed values
and ratios are in billionths. Ratios divide by m log² m, with natural logarithms.
The last column before the signed intervals records the highest nonzero endpoint.
It may be below the nominal limit when a band has zero weight.
"""

import argparse
import csv
from itertools import groupby
from math import fsum, isqrt, log
from pathlib import Path

from combined_checks import weight_costs
from dyadic_checks import SCALE, check_log_constants
from first_checks import theta_errors
from interval_overlap import depth, row_weights
from neighbour_checks import FIELDS, inside, table
from stretch_checks import magnitude, starts

ROOTS = (2766, 9497, 65536, 99509, 103354, 131072)
RAW = 'm,a,r,last,log_lo,b_lo,b_hi,h_lo,h_hi,res_lo,res_hi'
OUT = ('m,a,k,p,r,original_limit,shifted_limit,last,b_lo,b_hi,h_lo,h_hi,res_lo,res_hi,'
       'b_ratio_lo,b_ratio_hi,h_ratio_lo,h_ratio_hi,res_ratio_lo,res_ratio_hi')


def signed_ratio(lo, hi, m, lg):
    """Enclose signed values divided by m log² m, still in billionths."""
    assert lo <= hi and lg > 0
    return (lo*SCALE**2//(m*(lg if lo < 0 else lg+100)**2),
            -((-hi*SCALE**2)//(m*(lg+100 if hi < 0 else lg)**2)))


def combined_rows(n, a, r, w, b, e):
    """Combine all copies of each row before multiplying by its prime error."""
    before = after = active = cancelled = from_eight = 0
    terms = []
    for j in range(1, n//(a*(r+1))+1):
        t = n//j
        # The band index floor(t/d) must lie in [a, 2a).
        pieces = [-b[d]*w[t//d] for d in range(max(r, t//(2*a))+1, t//a+1)]
        unsigned = sum(map(abs, pieces))
        weight = sum(pieces)
        before += unsigned
        after += abs(weight)
        if j >= 8:
            from_eight += abs(weight)
        active += unsigned > 0
        cancelled += unsigned > 0 and weight == 0
        terms.append(weight*(e[j]-e[j-1]))
    return fsum(terms), (before, after, active, cancelled, from_eight)


def direct(m, a, k, r, bounds):
    """Independent small example. Sum the literal definitions without grouping."""
    n = m*m
    e = theta_errors(n//a)
    w = row_weights(k, 2*a)
    weights, b = depth(r, n//a)
    # B(n//d) vanishes after d = n//a because then both endpoints are zero.
    samples = [0.0] + [
        fsum(w[q]*(e[x//q]-e[x//(q+1)]) for q in range(a, 2*a))
        for x in (n//d for d in range(1, n//a+1))]
    h = -fsum(b[d]*samples[d] for d in range(r+1, len(samples)))
    alt = fsum(weights[s]*fsum(samples[d] for d in range(s, len(samples), 2*s))
               for s in range(1, r+1))
    alt -= fsum(weights[s]*fsum(samples[d] for d in range(2*s, len(samples), 2*s))
                for s in range(1, r+1))
    assert abs(samples[1]-h-alt) < 1e-6
    by_row, counts = combined_rows(n, a, r, w, b, e)
    assert abs(by_row-h) < 1e-6
    inside(by_row, *bounds[2:4])
    assert (m, a, k, r) == (2766, 120, 39, 2)
    assert counts == (6555668, 911750, 21252, 47, 911581)
    # log(m) < 8 by the checked log enclosure, and |∆E(j)| >= 1 for j >= 8.
    assert counts[-1] > 5*m*8**2
    for j, value in enumerate((samples[1], h, alt)):
        inside(value, *bounds[2*j:2*j+2])


def check(stream):
    rows = csv.reader(stream)
    assert next(rows) == RAW.split(',')
    check_log_constants()
    costs = weight_costs(5*(1+int(log(max(ROOTS))))-1)
    for m in ROOTS:
        n = m*m
        k = 5*(1+int(log(m)))-1
        p = min(k**3, isqrt(k*m))
        for a in starts(m):
            if 2*a > m or a >= p or a*k*k >= m*costs[k]:
                break
            r = p//a
            root, start, depth_r, last, lg, *bounds = map(int, next(rows))
            assert (root, start, depth_r) == (m, a, r)
            assert lg <= log(m)*SCALE <= lg+100
            assert lg//SCALE == (lg+100)//SCALE == int(log(m))
            assert a*a < k*m and r >= 1
            top = n//a
            cap = n//(a*(r+1))
            assert 0 < last <= cap <= n//(p+1) and cap <= n//(2*a)
            # Independently find the highest endpoint with a nonzero coefficient.
            # In these examples it occurs at a unique first product d*q.
            w = row_weights(k, 2*a)
            _, b = depth(r, 2*r+2)
            q = next(t for t in range(a, 2*a) if w[t])
            d = next(t for t in range(r+1, len(b)) if b[t])
            assert n//(d*q) == last > n//(d*q+1)
            bl, bh, hl, hh, rl, rh = bounds
            # The original and shifted rows are disjoint, even at a shared endpoint.
            assert (bl-hh, bh-hl) == (rl, rh)
            if m == ROOTS[0]:
                assert lg+100 < 8*SCALE
                direct(m, a, k, r, bounds)
            ratios = [x for j in (0, 2, 4)
                      for x in signed_ratio(*bounds[j:j+2], m, lg)]
            yield (m, a, k, p, r, top, cap, last, *bounds, *ratios)
    assert next(rows, None) is None


def compare_neighbours(path, results):
    todo = {(row[0], row[1]): row[8:10] for row in results}
    with path.open() as stream:
        rows = csv.reader(stream)
        assert next(rows) == FIELDS.split(',')
        for row in rows:
            key = int(row[0]), int(row[1])
            if key in todo:
                assert int(row[2]) == 2*key[1]
                assert tuple(map(int, row[3:5])) == todo.pop(key)
    assert not todo


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scan', type=Path)
    parser.add_argument('--neighbours', type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    with args.scan.open() as stream:
        results = list(check(stream))
    if args.neighbours:
        compare_neighbours(args.neighbours, results)
    assert len(results) == 19
    assert [(row[0], row[1]) for row in results if row[9] < 0 < row[10]
            or row[11] < 0 < row[8]] == [(65536, 180)]
    table('shift-examples.csv', OUT, results, args.write)
    print(len(results), 'early groups checked')
    print('m, largest original endpoint, largest shifted endpoint, '
          'sums of absolute ratios for B, H, residual')
    for m, group in groupby(results, key=lambda row: row[0]):
        blocks = list(group)
        totals = [tuple(sum(magnitude(*row[j:j+2])[i] for row in blocks) for i in (0, 1))
                  for j in (14, 16, 18)]
        print(m, max(row[5] for row in blocks), max(row[7] for row in blocks), *totals)
