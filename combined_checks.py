"""Split the separate stretch cost at Q K² >= m A(K).

Use both full scans from STRETCHES.md. Ratios and peak bounds in the CSV are
in billionths after division by m log² m. Each range, level and example is
summarised separately. For a component vanishing throughout a sample, the
peak height and runner-up are blank.
"""

import argparse
import csv
from collections import Counter, defaultdict
from math import log
from pathlib import Path

from divisor_periods import primes_through
from dyadic_checks import SCALE, check_log_constants
from interval_overlap import depth, row_weights
from neighbour_checks import FIELDS, LAST, table
from stretch_checks import HEADER, magnitude, ratio, starts

EXAMPLES = {920, 2766, 9497, 65536, 99509, 103353, 103354, 131072}
PARTS = ('total', 'core', 'tail')
COUNTS = ('core_early', 'core_late', 'core_runs', 'tail_early', 'tail_late', 'tail_runs')
OUT = ('sample,first,last,level,k,weight_cost,' + ','.join(COUNTS) + ',' +
       ','.join(part+'_'+key for part in PARTS for key in ('m', 'lo', 'hi', 'next_hi')))


def weight_costs(last):
    """Check the elimination recurrence independently using the Möbius function."""
    mu = [1]*(last+1)
    for p in primes_through(last):
        for d in range(p, last+1, p):
            mu[d] *= -1
        for d in range(p*p, last+1, p*p):
            mu[d] = 0
    weights, _ = depth(last, last)
    cost = [0]
    for k in range(1, last+1):
        assert weights[k] == mu[k] + (0 if k % 2 else 2*weights[k//2])
        cost.append(cost[-1]+abs(weights[k]))
        assert cost[k] <= k + 2*cost[k//2] <= k*k.bit_length()
    return cost


def first_band_example():
    """An explicit lower bound for taking absolute values row by row."""
    # 0.69 < log 2 < 0.70 by the same rational bounds as check_log_constants.
    m, level = 2**22, 16
    assert 1500 < 22*69 < 22*70 < 1600
    q, k = 15*level, 5*level-1
    weight = weight_costs(k)[k]
    assert q*k*k < m*weight and q*q < m*k and 2*q <= m
    w = row_weights(k, q)[q]
    assert w == -8
    size = m*m//q-m*m//(q+1)
    assert abs(w)*size > 2*m*level**2
    print('First band at', m, 'length', size, 'rowwise lower bound', abs(w)*size)


def peak(values):
    """Require disjoint enclosures for the highest reading and all others."""
    lo, hi, m = max(values)
    if hi == 0:
        assert all(u == 0 for _, u, _ in values)
        return '', 0, 0, ''
    runner_up = max((u for _, u, root in values if root != m), default=None)
    assert runner_up is None or runner_up < lo, (m, lo, runner_up)
    return m, lo, hi, runner_up if runner_up is not None else ''


def original_peaks():
    with Path(__file__).with_name('stretch-peaks.csv').open() as f:
        return {(int(r['first']), int(r['last'])):
                tuple(int(r[key]) for key in ('m', 'peak_lo', 'peak_hi', 'next_hi'))
                for r in csv.DictReader(f) if r['reading'] == 'total_separate'}


def check(neighbours, stretches):
    assert next(neighbours) == FIELDS.split(',')
    assert next(stretches) == HEADER.split(',')
    check_log_constants()
    first_band_example()
    cost = weight_costs(5*(1+int(log(2*LAST)))-1)
    peaks, counts = defaultdict(lambda: defaultdict(list)), defaultdict(Counter)
    late_core = []
    first_core = None
    for m in range(2, 2*LAST+1):
        level = 1+int(log(m))
        k = 5*level-1
        weight = cost[k]
        groups = Counter()
        core, tail = [0, 0], [0, 0]
        first_tail = None
        log_lo = None
        for q in starts(m):
            old = tuple(map(int, next(neighbours)))
            assert old[:3] == (m, q, min(2*q, m))
            if log_lo is None:
                log_lo = old[-1]
                assert log_lo//SCALE == (log_lo+100)//SCALE == level-1
                assert log_lo <= SCALE*log(m) <= log_lo+100
            assert old[-1] == log_lo
            if 2*q > m:
                continue
            if q*k*k < m*weight:
                if first_core is None:
                    first_core = m
                assert first_tail is None
                assert q*k < m*k.bit_length()
                part, subtotal = 'core', core
            else:
                part, subtotal = 'tail', tail
                if first_tail is None:
                    first_tail = q
            length = m*m//q - m*m//(2*q)
            prime_lo, prime_hi = old[8:10]
            assert length > 0 and 0 <= prime_lo <= prime_hi
            # Test the sharper per-group inequalities using the lower
            # endpoint of the prime sum on their right-hand side.
            if q*q < k*m:
                groups[part+'_early'] += 1
                low, high = magnitude(*old[3:5])
                assert high <= 3*weight*(prime_lo+length*SCALE)
            else:
                row = tuple(map(int, next(stretches)))
                assert row[:2] == (m, q) and row[7] == log_lo
                runs, low, high = row[2:5]
                assert 0 <= runs < q and high <= 6*weight*prime_lo
                groups[part+'_late'] += 1
                groups[part+'_runs'] += runs
                if part == 'core':
                    late_core.append((m, q, runs))
            assert 0 <= low <= high
            subtotal[0] += low
            subtotal[1] += high
        if first_tail is not None:
            top = m*m//first_tail
            assert tail[1] <= 15*weight*top*SCALE <= 15*k*k*m*SCALE
        total = core[0]+tail[0], core[1]+tail[1]
        samples = [('range', 1 if m <= LAST else 2), ('level', level)]
        if m in EXAMPLES:
            samples.append(('example', m))
            print('m, first tail, core groups', m, first_tail,
                  groups['core_early']+groups['core_late'])
        for sample in samples:
            counts[sample].update(groups)
        for part, bounds in zip(PARTS, (total, core, tail)):
            scaled = ratio(bounds, m, log_lo, power=2) if bounds[1] else (0, 0)
            for sample in samples:
                peaks[sample][part].append((*scaled, m))
    assert next(neighbours, None) is None and next(stretches, None) is None
    assert first_core == 2766
    assert late_core == [(m, 2880, 16) for m in range(103354, 2*LAST+1)]
    previous = original_peaks()
    summary = []
    for kind in ('range', 'level', 'example'):
        for sample in sorted(s for s in peaks if s[0] == kind):
            data = peaks[sample]
            first, last = data['total'][0][2], data['total'][-1][2]
            level = 1+int(log(first))
            k = 5*level-1
            params = (level, k, cost[k]) if int(log(last))+1 == level else ('', '', '')
            stats = tuple(counts[sample][key] for key in COUNTS)
            total, core, tail = (peak(data[key]) for key in PARTS)
            if kind == 'range':
                assert total == previous[first, last]
            summary.append((kind, first, last, *params, *stats, *total, *core, *tail))
    return summary


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('neighbours', type=Path)
    parser.add_argument('stretches', type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    with args.neighbours.open() as n, args.stretches.open() as s:
        results = check(csv.reader(n), csv.reader(s))
    table('combined-scan.csv', OUT, results, args.write)
    print(OUT)
    for row in results:
        print(*row, sep=',')
