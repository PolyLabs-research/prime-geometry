"""Reproduce the combined reading, translated samples and first sign reversals.

Supply scanner CSV, trace CSV and the control run (with or without --signed).
Use --write to update the committed tables. Endpoints are in billionths.
"""

import argparse
import csv
from fractions import Fraction
from math import log
from pathlib import Path

from front_checks import first_hits
from interval_overlap import depth, row_weights

UNIT = 10**9
SAMPLES = {0: 'H2', 1: 'T1', 2: 'T2', 3: 'T3', 16: 'T16', 256: 'T256', 4096: 'T4096'}
KINDS = 'both_zero a_only g_only reinforce cancel partial reverse'.split()


def check_logs():
    unit = 1 << 58
    two = 199786072581291494
    partial = sum(Fraction(2*unit, j*3**j) for j in range(1, 42, 2))
    tail = Fraction(2*unit, 43*3**43)*Fraction(9, 8)
    assert 0 < partial-two < partial+tail-two < 1
    assert 2*21*(Fraction(9, 8)+1)+tail < 91
    # Within each cell of the 4096-point table the residual z < 2^-13.
    rest = Fraction(2*unit, 5*2**65)/(1-Fraction(1, 2**26))
    assert rest < 1 and 36+91+2*(1+Fraction(2, 3)+1)+rest < 150


def check_wave(row):
    m, a, k, r, d, e, c = (row[key] for key in 'makrdec')
    w = row_weights(k, 2*a)
    coeff, b = depth(r, 6*e)
    assert c == -w[a]*b[d] and a*e <= (a+1)*d and r < d < e <= 2*r
    assert c == depth(d, d)[0][d]*depth(k+1, k+1)[0][k+1]
    # Merge equal widths in the two parity formulas, then check the
    # original definition by individual copies and explicit alternation.
    weights = {a*e: c, a*d: -c}
    for q in range(a, 2*a):
        for i in range(1, r+1):
            v = w[q]*coeff[i]
            if v:
                weights[q*i] = weights.get(q*i, 0)-v
                weights[(q+1)*i] = weights.get((q+1)*i, 0)+v
    assert sum(weights.values()) == 0 and max(weights) <= 2*a*r
    for t in [a*e, 2*a*d-1, 2*a*d, 2*a*e-1, 2*a*e, 3*a*d, 5*a*e+1]:
        old = -sum(b[h]*w[t//h] for h in range(max(d, t//(2*a)+1), t//a+1))
        copy = c*sum((-1)**s for s in range(t//(a*e)+1, t//(a*d)+1))
        assert old+copy == sum(v for u, v in weights.items() if t//u % 2)
    assert row['rows'] == m*m//(a*e)


def check_row(row, expected, control):
    m, a, k, p, r, d, e, bd, _, w, first, _ = expected
    assert [row[key] for key in 'makprdec'] == [m, a, k, p, r, d, e, -bd*w]
    check_wave(row)
    assert sum(row[key] for key in KINDS) == row['rows'] == first-1
    support = sum(row[key] for key in KINDS[2:])
    assert control[:3] == [m, row['primes'], support]
    assert row['G_weight'] == abs(row['c'])*support
    if len(control) == 4:
        assert row['G_lo'] <= control[3] <= row['G_hi']
    assert row['A_lo']+row['G_lo'] <= row['H2_lo'] <= row['H2_hi'] <= row['A_hi']+row['G_hi']
    assert row['A_abs_hi'] < row['H2_abs_lo'] <= row['H2_abs_hi'] < row['A_abs_lo']+row['G_abs_lo']
    for name in ('A', 'G', 'H2'):
        lo, hi = row[name+'_lo'], row[name+'_hi']
        assert lo <= hi and max(abs(lo), abs(hi)) < row[name+'_abs_lo']
    assert max(abs(row['H2_lo']), abs(row['H2_hi'])) < min(abs(row['A_lo']), abs(row['A_hi']))
    assert row['A_lo']*row['A_hi'] > 0
    for name in SAMPLES.values():
        assert row[name+'_lo'] <= row[name+'_hi']


def endpoints(row, x):
    name = SAMPLES[x]
    return row[name+'_lo'], row[name+'_hi']


def check_trace(rows, trace):
    width = 4097
    assert len(trace) == width*len(rows)
    for i, row in enumerate(rows):
        a, r, m = row['a'], row['r'], row['m']
        series = trace[i*width:(i+1)*width]
        for x, point in enumerate(series):
            assert point['m'] == m and point['x'] == x and point['lo'] <= point['hi']
            assert point['lo']*point['hi'] > 0, 'unresolved sign'
            if x in SAMPLES:
                lo, hi = endpoints(row, x)
                assert point['lo'] <= lo <= hi <= point['hi']
        flips = [x for x in range(1, width) if series[x]['lo']*series[x-1]['lo'] < 0]
        x = flips[0]
        assert x <= a*r*(2*a*r+1)
        lo, hi = endpoints(row, 0)
        left, right = endpoints(row, x)
        cost = max(abs(left-hi), abs(right-lo))
        print(f'm={m:,} first reversal {x:,}, T(0) {(lo+hi)/(2*UNIT):,.2f}, '
              f'T(x) {(left+right)/(2*UNIT):,.2f}, '
              f'boundary cost {cost/(UNIT*m*log(m)**2):.6%} of scale, '
              f'{len(flips)} changes through shift 4096')


def load(path):
    with path.open() as f:
        return [{k: int(v) for k, v in row.items()} for row in csv.DictReader(f)]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('scan', 'trace', 'control'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    check_logs()
    rows, trace = load(args.scan), load(args.trace)
    control = [list(map(int, line.split())) for line in args.control.read_text().splitlines()]
    assert len(rows) == 2 and all(len(c) in (3, 4) for c in control)
    for row, (_, expected), check in zip(rows, first_hits(), control, strict=True):
        check_row(row, expected, check)
    check_trace(rows, trace)
    for name, table in [('mix-examples.csv', rows), ('mix-trace.csv', trace)]:
        path = Path(__file__).with_name(name)
        if args.write:
            with path.open('w') as f:
                writer = csv.DictWriter(f, list(table[0]), lineterminator='\n')
                writer.writeheader()
                writer.writerows(table)
        assert table == load(path)


if __name__ == '__main__':
    main()
