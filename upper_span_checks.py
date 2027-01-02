"""Check the directed half-period scan and print certified scale ratios.

Supply the CSV from upper_span.cpp. Use --write to refresh the saved data.
Each row certifies the largest absolute interval sum for a single width,
before applying any width coefficient. The signed witness on l < y <= h
has the indicated sign. Span endpoints are in billionths.
"""

import argparse
import csv
from fractions import Fraction
from pathlib import Path

from interval_overlap import depth
from mix_checks import UNIT, check_logs, load
from upper_checks import widths


def harmonic(k):
    a = depth(k, k)[0]
    return sum(Fraction(abs(a[i]), i) for i in range(1, k+1))


def log_bounds(m):
    # log(m) = k*log(2) + log(m/2^k). Both series use 0 <= z <= 1/3.
    def terms(z):
        lo = sum(2*z**j/j for j in range(1, 42, 2))
        return lo, lo + 2*z**43/(43*(1-z*z))

    k = m.bit_length()-1
    a = terms(Fraction(1, 3))
    b = terms(Fraction(m-2**k, m+2**k))
    return tuple(k*x+y for x, y in zip(a, b))


def rounded(lo, hi):
    # Both endpoints round to the same six decimal places.
    assert 0 < lo <= hi
    v = round(lo*10**6)
    assert round(hi*10**6) == v
    return f'{v//10**6}.{v%10**6:06}'


def check(sample, rows):
    m, a, k, r, d, e = (sample[key] for key in 'makrde')
    coeff = widths(sample)
    active = sorted(coeff)
    chosen = sorted({active[0], active[len(active)//2], active[-1], a*d, a*e})
    assert [row['u'] for row in rows] == chosen
    log_lo, log_hi = log_bounds(m)
    H = 12*harmonic(k)*harmonic(r) + 2
    print(f'm={m:,}  H={rounded(H, H)}')
    # At these short waits every active width uses exactly offsets 1…x.
    # The weighted prefix column is therefore the signed-pair part of
    # paired_common_offset after taking one absolute value per width.
    steps = [r for r in load(Path(__file__).with_name('upper-examples.csv')) if r['m'] == m]
    last = steps[-1]
    x = last['x']
    assert x <= active[0] and 2*(2*a*r) <= m
    count = sum(abs(c)*min(x, u) for u, c in coeff.items())
    total_lo = last['prefix_abs_lo'] + UNIT*count*5*(1+2*log_lo)
    total_hi = last['prefix_abs_hi'] + UNIT*count*5*(1+2*log_hi)
    assert max(-sum(z['signed_lo'] for z in steps), sum(z['signed_hi'] for z in steps)) <= total_lo
    pct = rounded(100*total_lo/(UNIT*m*log_hi**2), 100*total_hi/(UNIT*m*log_lo**2))
    print(f'  x={x}  paired_common_offset cost {pct}% of S')
    for row in rows:
        u = row['u']
        assert row['m'] == m and row['start'] == a*e
        assert u in active and a <= u <= 2*a*r
        assert 0 <= row['l'] < row['h'] <= u and abs(row['sign']) == 1
        assert 0 < row['span_lo'] <= row['span_hi']
        lo = u*row['span_lo']/(UNIT*m*log_hi**2)
        hi = u*row['span_hi']/(UNIT*m*log_lo**2)
        print(f'  u={u:6}  witness ({row["l"]}, {row["h"]}]  '
              f'u*span/S={rounded(lo, hi)}  H*u*span/S={rounded(H*lo, H*hi)}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scan', type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    check_logs()
    rows = load(args.scan)
    samples = load(Path(__file__).with_name('mix-examples.csv'))
    assert len(samples) == 2
    assert {r['m'] for r in rows} == {s['m'] for s in samples}
    for sample in samples:
        check(sample, [r for r in rows if r['m'] == sample['m']])
    path = Path(__file__).with_name('upper-spans.csv')
    if args.write:
        with path.open('w') as f:
            writer = csv.DictWriter(f, list(rows[0]), lineterminator='\n')
            writer.writeheader()
            writer.writerows(rows)
    assert rows == load(path)


if __name__ == '__main__':
    main()
