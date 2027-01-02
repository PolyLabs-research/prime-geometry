"""Check the larger-row scans up to the first reversal.

Supply the output CSV of upper_scan.cpp. Use --write to refresh the table.
Each row describes the unit step ending at x. All endpoints are in
billionths. signed and hit_abs include all hits before pairing. paired,
pair_abs and width_abs restrict to complete pairs, taking absolute values
never, per pair or after summing the pairs at each width. edge and edge_abs
record the remaining hits. prefix_abs first adds all complete pairs over
steps 1 through x at each width, then sums the magnitudes over widths.
dyadic_abs groups complete pairs by width and doubling range of their
first unshifted quotient t, starting at Qe. It uses only step x.
"""

import argparse
import csv
from decimal import Decimal, localcontext
from math import isqrt, log
from pathlib import Path

from divisor_periods import primes_through
from interval_overlap import depth, row_weights
from mix_checks import UNIT, check_logs, load

COSTS = 'signed hit_abs paired pair_abs width_abs edge edge_abs prefix_abs dyadic_abs'.split()


def widths(sample):
    """Use the first difference of the row weights at each endpoint."""
    a, k, r, d, e, c = (sample[key] for key in 'akrdec')
    w = row_weights(k, 2*a)
    w[a-1] = w[2*a] = 0
    coeff = depth(r, r)[0]
    z = {a*e: c, a*d: -c}
    for q in range(a, 2*a+1):
        v = w[q-1] - w[q]
        for i in range(1, r+1):
            z[q*i] = z.get(q*i, 0) + v*coeff[i]
    assert sum(z.values()) == 0 and max(z) <= 2*a*r
    return {u: v for u, v in z.items() if v}


def check_edges(row, start, z):
    """Independently identify unpaired hits from the high end and
    recompute every one of their short bands at high decimal precision.
    This is a numerical cross-check of the integer log enclosures.
    """
    m, x = row['m'], row['x']
    assert row['widths'] == len(z) and 2*max(z) <= m
    n = m*m
    top = n//(m-max(z))
    prime = bytearray([1])*(top-m+1)
    for p in primes_through(isqrt(top)):
        for j in range((m//p+1)*p, top+1, p):
            prime[j-m] = 0
    pairs = edges = 0
    with localcontext() as ctx:
        ctx.prec = 40
        signed = absolute = Decimal(0)
        for u, c in z.items():
            h = (m+x-1)//u
            count = h - (start+x-1)//u
            pairs += count//2
            if count % 2:
                edges += 1
                t = h*u-x
                assert m-u <= t < m and (t-start)//u % 2 == 0
                left, right = n//(t+1), n//t
                assert m <= left < right <= top and right-left <= 5
                band = sum(Decimal(j).ln() for j in range(left+1, right+1)
                           if prime[j-m]) - (right-left)
                v = band*(c if h % 2 else -c)
                signed += v
                absolute += abs(v)
        assert row['edge_lo'] <= signed*UNIT <= row['edge_hi']
        assert row['edge_abs_lo'] <= absolute*UNIT <= row['edge_abs_hi']
    assert row['pairs'] == pairs and row['edges'] == edges


def check(sample, rows, bins):
    m = sample['m']
    start = sample['a']*sample['e']
    small, total = bins[-2:]
    steps = total['x']
    assert small['bin'] == -2 and total['bin'] == -1 and len(rows) == steps
    assert small['y_lo'] == m+steps-1 and total['y_lo'] == start
    z = widths(sample)
    # These shifts are shorter than a half-period of every active width.
    assert steps <= min(z)
    prefix = paired_lo = paired_hi = 0
    for x, row in enumerate(rows, 1):
        assert row['m'] == m and row['x'] == x
        check_edges(row, start, z)
        for name in COSTS:
            assert row[name+'_lo'] <= row[name+'_hi']
        for key in ['paired', 'signed', 'edge']:
            cost = {'paired': 'width_abs', 'signed': 'hit_abs', 'edge': 'edge_abs'}[key]
            assert max(-row[key+'_lo'], row[key+'_hi']) <= row[cost+'_hi']
        for suffix in ('_lo', '_hi'):
            # Errors of independently rounding the two summands outwards.
            delta = row['signed'+suffix] - row['paired'+suffix] - row['edge'+suffix]
            assert delta in ((0, 1) if suffix == '_lo' else (0, -1))
        assert 0 < row['width_abs_hi'] < row['dyadic_abs_lo']
        assert row['dyadic_abs_hi'] < row['pair_abs_lo']
        assert row['pair_abs_hi'] + row['edge_abs_hi'] < row['hit_abs_lo']
        prefix += row['width_abs_hi']
        paired_lo += row['paired_lo']
        paired_hi += row['paired_hi']
        assert max(-paired_lo, paired_hi) < row['prefix_abs_lo'] <= row['prefix_abs_hi'] <= prefix
        if x == 1:
            assert row['prefix_abs_lo'] == row['width_abs_lo']
            assert row['prefix_abs_hi'] == row['width_abs_hi']

    # The previous scanner classifies strips by y >= m+steps. Earlier
    # steps would use y >= m+x. Check the difference has weight zero in
    # these examples before comparing the entire accumulated change.
    for y in range(m+1, m+steps):
        assert sum(c if y//u % 2 else -c for u, c in z.items() if y % u == 0) == 0
    for key, terms in [('last', rows[-1:]), ('signed', rows)]:
        # Combining coefficients first gives a narrower log enclosure.
        assert sum(r['signed_lo'] for r in terms) <= total[key+'_lo'] - small[key+'_hi']
        assert total[key+'_hi'] - small[key+'_lo'] <= sum(r['signed_hi'] for r in terms)
    last = rows[-1]
    band_lo = total['last_abs_lo'] - small['last_abs_hi']
    band_hi = total['last_abs_hi'] - small['last_abs_lo']
    assert last['width_abs_hi'] + last['edge_abs_hi'] < band_lo <= band_hi < last['pair_abs_lo']
    scale = UNIT*m*log(m)**2
    for row in rows:
        print(f'm={m:,} x={row["x"]}  ' +
              '  '.join(f'{key} {row[key+"_hi"]/scale:.6%}' for key in COSTS))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scan', type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    check_logs()
    rows = load(args.scan)
    samples = load(Path(__file__).with_name('mix-examples.csv'))
    bins = load(Path(__file__).with_name('reversal-examples.csv'))
    assert len(samples) == 2
    offset = 0
    for sample in samples:
        group = [b for b in bins if b['m'] == sample['m']]
        end = offset + group[-1]['x']
        check(sample, rows[offset:end], group)
        offset = end
    assert offset == len(rows)
    path = Path(__file__).with_name('upper-examples.csv')
    if args.write:
        with path.open('w') as f:
            writer = csv.DictWriter(f, list(rows[0]), lineterminator='\n')
            writer.writeheader()
            writer.writerows(rows)
    assert rows == load(path)


if __name__ == '__main__':
    main()
