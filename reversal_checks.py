"""Check the two first-reversal scans against the direct translated readings.

Supply the CSV from reversal_scan.cpp. Use --write to refresh the saved table.
Each bin covers y_lo < y <= y_hi. Nonnegative bins double the starting
boundary Qe. Bin -1 is the full sum. Bin -2 starts at y=m+x, which selects
precisely j <= m for the last unit step.

strips counts nonempty intervals and active counts those with nonzero jump.
rows and active_rows sum their respective widths with multiplicity. primes
counts prime incidences on active intervals. signed and absolute enclose the
signed sum and the sum of magnitudes after combining all rows of each strip.
last and last_abs restrict each contribution to the last step. All cost
endpoints are outward-rounded billionths.
"""

import argparse
import csv
from math import isqrt, log
from pathlib import Path

from interval_overlap import depth, row_weights
from mix_checks import UNIT, check_logs, endpoints, load

COUNTS = 'strips active rows active_rows primes'.split()
COSTS = 'signed absolute last last_abs'.split()


def check_first_bin(row, sample):
    """Compute jumps from individual parity widths on the first full bin."""
    a, k, r, d, e, c = (sample[key] for key in 'akrdec')
    n, x, lo, hi = row['m']**2, row['x'], row['y_lo'], row['y_hi']
    weights = row_weights(k, 2*a)
    coeff = depth(r, r)[0]
    jumps = [0]*(hi+1)

    def contribute(width, value):
        for y in range(width, hi+1, width):
            jumps[y] += value
            value = -value

    for q in range(a, 2*a):
        for i in range(1, r+1):
            v = weights[q]*coeff[i]
            if v:
                contribute(q*i, -v)
                contribute((q+1)*i, v)
    contribute(a*e, c)
    contribute(a*d, -c)
    used = [y for y in range(lo+1, hi+1) if jumps[y]]
    assert len(used) == row['active']
    assert sum(n//max(lo, y-x)-n//y for y in used) == row['active_rows']


def check_bin(row, m, x, start):
    n, lo, hi = m*m, row['y_lo'], row['y_hi']
    assert row['m'] == m and row['x'] == x and start <= lo < hi <= n+x

    def widths(left, right):
        # Sum the strip widths by telescoping the x individual unit steps.
        return sum(n//max(start, left-i)-n//max(start, right-i) for i in range(x))

    # Before y(y-x) exceeds Nx, every unclipped interval has width >= 1.
    # The clipped ones still include the first band, known nonempty here.
    # Beyond this point the widths are 0 or 1, so the width sum counts them.
    cut = (x+isqrt(x*x+4*x*n))//2
    assert start+x <= cut and n//start > n//(start+1)
    mid = min(hi, max(lo, cut))
    assert row['strips'] == mid-lo+widths(mid, hi)
    assert row['rows'] == widths(lo, hi)
    assert 0 <= row['active'] <= min(row['strips'], row['active_rows'])
    assert 0 <= row['primes'] <= row['active_rows'] <= row['rows']
    for key in COSTS:
        assert row[key+'_lo'] <= row[key+'_hi']
        if not row['active']:
            assert row[key+'_lo'] == row[key+'_hi'] == 0
    for signed, absolute in [('signed', 'absolute'), ('last', 'last_abs')]:
        assert 0 <= row[absolute+'_lo']
        assert max(-row[signed+'_lo'], row[signed+'_hi']) <= row[absolute+'_hi']
        if x == 1:
            for suffix in ('_lo', '_hi'):
                assert row[signed+suffix] == row['signed'+suffix]
                assert row[absolute+suffix] == row['absolute'+suffix]


def check(rows, sample):
    m, start = sample['m'], sample['a']*sample['e']
    bins, small, total = rows[:-2], rows[-2], rows[-1]
    x = total['x']
    assert 1 <= x <= 3
    # Direct values from mix_scan.cpp enclose every shift through x.
    samples = [endpoints(sample, i) for i in range(x+1)]
    assert all(lo <= hi and lo*hi > 0 for lo, hi in samples)
    assert all(lo*samples[-1][0] < 0 for lo, hi in samples[:-1])
    end = m*m+x
    assert bins and bins[-1]['y_hi'] == end
    for i, row in enumerate(bins):
        assert row['bin'] == i and row['y_lo'] == start << i
        assert row['y_hi'] == min(end, start << (i+1))
    assert small['bin'] == -2 and small['y_lo'] == m+x-1 and small['y_hi'] == end
    assert total['bin'] == -1 and total['y_lo'] == start and total['y_hi'] == end
    for row in rows:
        check_bin(row, m, x, start)
    check_first_bin(bins[0], sample)
    assert total['rows'] == x*sample['rows']
    for key in COUNTS:
        assert total[key] == sum(row[key] for row in bins)
    for key in COSTS:
        # Each independent outward rounding costs less than one output unit.
        assert 0 <= total[key+'_lo']-sum(row[key+'_lo'] for row in bins) < len(bins)
        assert 0 <= sum(row[key+'_hi'] for row in bins)-total[key+'_hi'] < len(bins)
    for key, i in [('signed', 0), ('last', x-1)]:
        assert samples[x][0]-samples[i][1] <= total[key+'_lo']
        assert total[key+'_hi'] <= samples[x][1]-samples[i][0]
    scale = UNIT*m*log(m)**2
    print(f'm={m:,} first reversal {x}, signed change {total["signed_hi"]/scale:+.6%}, '
          f'strip cost {total["absolute_hi"]/scale:.6%}, '
          f'last step cost {total["last_abs_hi"]/scale:.6%}, '
          f'of which rows j <= m cost {small["last_abs_hi"]/scale:.6%} of scale')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scan', type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    check_logs()
    rows = load(args.scan)
    samples = load(Path(__file__).with_name('mix-examples.csv'))
    assert len(samples) == 2
    offset = 0
    for sample in samples:
        end = next(i+1 for i in range(offset, len(rows)) if rows[i]['bin'] == -1)
        check(rows[offset:end], sample)
        offset = end
    assert offset == len(rows)
    path = Path(__file__).with_name('reversal-examples.csv')
    if args.write:
        with path.open('w') as f:
            writer = csv.DictWriter(f, list(rows[0]), lineterminator='\n')
            writer.writeheader()
            writer.writerows(rows)
    assert rows == load(path)


if __name__ == '__main__':
    main()
