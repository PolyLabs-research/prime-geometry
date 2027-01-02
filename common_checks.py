"""Check the two common-shift scans and the direct half-period computation.

Run without arguments to check the saved CSVs. To verify fresh scanner
output, pass the paths from common_scan, common_small and common_half
in that order. Add --write to refresh the saved tables. All raw numbers
except the indices are signed integers in billionths.
"""
import argparse
import csv
from math import isqrt
from pathlib import Path

from mix_checks import UNIT, check_logs, load
from upper_checks import widths
from upper_span_checks import log_bounds

ROOT = Path(__file__).parent
N = 4096
COSTS = ['width_abs', 'length_abs', 'dyadic_abs', 'v2_abs']
TRACE = ROOT/'common-trace.csv'
HALF = ROOT/'common-half.csv'


def interval(row, key):
    prefix = key+'_' if key else ''
    a, b = row[prefix+'lo'], row[prefix+'hi']
    assert a <= b
    return a, b


def add(parts):
    a, b = zip(*parts)
    return sum(a), sum(b)


def scale(bounds, c):
    a, b = bounds
    return min(c*a, c*b), max(c*a, c*b)


def absolute(bounds):
    a, b = bounds
    return max(0, a, -b), max(-a, b)


def overlap(x, y):
    assert max(x[0], y[0]) <= min(x[1], y[1]), (x, y)


def energy(parts):
    """Outward enclosure for sqrt(number of classes times sum of squares)."""
    a, b = add((l*l, r*r) for l, r in map(absolute, parts))
    return isqrt(len(parts)*a), isqrt(len(parts)*b)+1


def target(m):
    lo, hi = log_bounds(m)
    return int(UNIT*m*lo**2), int(UNIT*m*hi**2)+1


def percent(bounds, s, digits=3):
    # Assert a common rounding for the two endpoints, using integers.
    f = 100*10**digits
    r = [(2*f*b+d)//(2*d) for b in bounds for d in s]
    assert min(r) == max(r), (r, bounds, s)
    return f'{r[0]/10**digits:.{digits}f}%'


def check_half(half, m, start, s, orders):
    assert [r['k'] for r in half] == list(range(orders))
    parts = [add([interval(r, 'large'), interval(r, 'small')]) for r in half]
    total = add(parts)
    lo, hi = scale(start, -2)
    overlap(total, (lo, hi))
    doubled = scale(s, 2)
    cost = add(map(absolute, parts))
    assert absolute(total)[1] < cost[0] and energy(parts)[1] < doubled[0]
    print('  Starting magnitude', percent(absolute(total), doubled, 4),
          'class cost', percent(cost, doubled), 'Cauchy bound', percent(energy(parts), doubled))


def check(sample, rows, half, trace, previous):
    m, a, r = (sample[k] for k in ('m', 'a', 'r'))
    w = widths(sample)
    orders = (2*a*r).bit_length()
    assert min(w) == a and max(w) <= 2*a*r and orders == 18
    assert [z['x'] for z in rows] == list(range(1, N+1))
    assert [z['x'] for z in trace] == list(range(N+1))
    s = target(m)
    start = interval(trace[0], '')
    first = next(i for i, t in enumerate(trace) if
                 all(y*z < 0 for y in start for z in interval(t, '')))
    assert first == len(previous)
    print(f'm={m:,}  reversal at {first}')
    check_half(half, m, start, s, orders)
    maxima = {k: [] for k in COSTS + ['energy', 'edges', 'small', 'paired', 'energy+edges+small']}
    crossings = []
    for x, row in enumerate(rows, 1):
        # The large and small row computations were run separately.
        # Compare their sum with the earlier direct translated readings.
        pairs, edge, small = (interval(row, k) for k in ('paired', 'edge', 'small'))
        actual = add([interval(trace[x], ''), scale(start, -1)])
        overlap(actual, add([pairs, edge, small]))
        if x <= first:
            overlap(interval(row, 'width_abs'), interval(previous[x-1], 'prefix_abs'))
            for name in ['paired', 'edge']:
                overlap(interval(row, name), add(interval(p, name) for p in previous[:x]))
        parts = [interval(row, 'class'+str(i)) for i in range(orders)]
        overlap(add(parts), pairs)
        overlap(add(map(absolute, parts)), interval(row, 'v2_abs'))
        costs = {key: interval(row, key) for key in COSTS}
        if x <= a:
            # All active widths fold to the same run, so only one group remains.
            overlap(costs['length_abs'], absolute(pairs))
        for key, v in costs.items():
            assert 0 <= v[0] <= costs['width_abs'][1] and absolute(pairs)[0] <= v[1]
            if key != 'width_abs':
                assert v[1] < s[0]
            maxima[key].append(v)
        if costs['width_abs'][0] > s[1]:
            crossings.append(x)
        else:
            assert costs['width_abs'][1] < s[0]
        e = energy(parts)
        assert costs['v2_abs'][0] <= e[1]
        leftovers = interval(row, 'edge_abs')
        assert absolute(edge)[0] <= leftovers[1]
        maxima['energy'].append(e)
        maxima['edges'].append(leftovers)
        maxima['small'].append(absolute(small))
        maxima['paired'].append(absolute(pairs))
        # A stronger finite test, including the smaller rows and all edges.
        bound = add([e, leftovers, absolute(small)])
        assert bound[1] < s[0]
        maxima['energy+edges+small'].append(bound)
    print('  First width cost above S', crossings[0], 'count', len(crossings))
    for key, values in maxima.items():
        peak = tuple(map(max, zip(*values)))
        print(f'  {key:18}', percent(peak, s, 2), 'at reversal', percent(values[first-1], s, 3))


def save(path, rows):
    with path.open('w') as f:
        writer = csv.DictWriter(f, list(rows[0]), lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scans', type=Path, nargs='*')
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    if len(args.scans) not in (0, 3) or (args.write and not args.scans):
        parser.error('Use three scanner outputs together or check the saved data with no arguments.')
    check_logs()
    if args.scans:
        large, small, half = map(load, args.scans)
        rows = []
        assert len(large) == len(small)
        for l, s in zip(large, small):
            assert (l['m'], l['x']) == (s['m'], s['x'])
            rows.append(l | s)
    else:
        rows, half = load(TRACE), load(HALF)
    samples = load(ROOT/'mix-examples.csv')
    trace = load(ROOT/'mix-trace.csv')
    prev = load(ROOT/'upper-examples.csv')
    assert len(samples) == 2 and len(rows) == 2*N and len(half) == 36
    for sample in samples:
        check(sample, *([z for z in table if z['m'] == sample['m']]
                        for table in (rows, half, trace, prev)))
    if args.write:
        save(TRACE, rows)
        save(HALF, half)
    if args.scans:
        assert rows == load(TRACE) and half == load(HALF)


if __name__ == '__main__':
    main()
