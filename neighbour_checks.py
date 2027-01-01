"""Check the full quotient-band scan, with integer enclosures in billionths.

Run python3 neighbour_checks.py /tmp/neighbour.csv after neighbour_scan.cpp.
Use --write to regenerate the small tables used in the research note.
"""

import argparse
import csv
import io
from fractions import Fraction
from collections import Counter, defaultdict
from math import fsum, log
from pathlib import Path

from divisor_periods import primes_through
from dyadic_checks import SCALE, check_log_constants
from first_checks import theta_errors
from interval_overlap import row_weights

LAST = 65536
FIELDS = 'm,a,b,signed_lo,signed_hi,gross_lo,gross_hi,drift,prime_lo,prime_hi,log_lo'
DIR = Path(__file__).parent


def inside(x, lo, hi):
    # Independent floating-point sanity check only. The sign decisions and
    # reported peak bounds below use integer arithmetic throughout.
    assert lo/SCALE-1e-6 <= x <= hi/SCALE+1e-6, (x, lo, hi)


def check_direct(row, w, e):
    m, a, b, lo, hi, gl, gh, drift, pl, ph, _ = row
    n = m*m
    length = n//a - n//b
    jumps = [e[n//q]-e[n//(q+1)] for q in range(a, b)]
    sizes = [n//q - n//(q+1) for q in range(a, b)]
    values = [x*y for x, y in zip(w[a:b], jumps)]
    inside(fsum(values), lo, hi)
    inside(fsum(map(abs, values)), gl, gh)
    inside(fsum(jumps)+length, pl, ph)
    assert sum(x*y for x, y in zip(w[a:b], sizes)) == drift
    # Sum the neighbouring-density formula directly, using exact centred
    # prefixes times the total length. No crossing into the next block.
    prefix = 0
    terms = []
    for i, size in enumerate(sizes):
        prefix += (w[a+i]*length-drift)*size
        if a+i+1 < b:
            terms.append(prefix/length*(jumps[i]/size-jumps[i+1]/sizes[i+1]))
    assert prefix == 0
    assert abs(fsum(terms)+drift*fsum(jumps)/length-fsum(values)) < 1e-6


def reading(row):
    """Enclose the local reading divided by m log m, returned in scale units."""
    m, a, b, lo, hi, _, _, drift, pl, ph, log_lo = row
    assert b == 2*a
    k = 5*(1+log_lo//SCALE)-1
    length = m*m//a - m*m//b
    if k*m <= a*a:
        mode = 'late'
        # Subtract (blockDensity-1)*drift before taking the absolute value.
        u = drift*(pl-SCALE*length)
        v = drift*(ph-SCALE*length)
        lo, hi = lo*length-max(u, v), hi*length-min(u, v)
    else:
        mode = 'early'
        length = 1
    assert lo <= hi
    lower = max(lo, -hi, 0)*SCALE//(length*m*(log_lo+100))
    upper = -((-max(hi, -lo)*SCALE)//(length*m*log_lo))
    assert 0 <= lower <= upper
    return mode, (lower, upper, m, a)


def refine_sign(row, k):
    """Resolve a signed total that straddles zero at the default precision."""
    m, a, b, lo, hi, _, _, drift, *_ = row
    n = m*m
    w = row_weights(k, b)
    unit = 10**15
    log2 = 693147180559945
    partial = sum(Fraction(2*unit, i*3**i) for i in range(1, 37, 2))
    tail = Fraction(2*unit, 37*3**37)*Fraction(9, 8)
    assert log2 < partial < partial+tail < log2+1
    # As in scan_prefix.hpp. The power recurrence contracts by at least
    # a factor of nine. Each division rounds down by less than one unit.
    assert 27 + 2*18*(Fraction(9, 8)+1) + tail < 128
    low = high = -drift*unit
    for p in primes_through(n//a):
        if p <= n//b:
            continue
        shift = p.bit_length()-1
        assert shift <= 27
        u, v = p-(1 << shift), p+(1 << shift)
        power = unit*u//v
        value = log2*shift
        for i in range(1, 37, 2):
            if not power:
                break
            value += 2*(power//i)
            power = power*(u*u)//(v*v)
        weight = w[n//p]
        low += weight*value+128*min(weight, 0)
        high += weight*value+128*max(weight, 0)
    assert lo*unit <= low*SCALE <= high*SCALE <= hi*unit
    assert low > 0 or high < 0
    print('Refined sign', m, a, low, high, 'in units of 10^-15')
    return 1 if low > 0 else -1


def check(rows):
    assert next(rows) == FIELDS.split(',')
    check_log_constants()
    peaks = defaultdict(list)
    signs, stats = Counter(), Counter()
    examples = []
    # Independent prime table for all heights to 1,024 and selected larger heights.
    direct = set(range(2, 1025)) | {13479, 16384, 65536}
    e = theta_errors(max(m*m//(15*(1+int(log(m)))) for m in direct))
    weights = {}
    for m in range(2, LAST+1):
        level = int(log(m))+1
        start = 15*level
        k = 5*level-1
        if m <= start:
            continue
        prev = None
        a = start
        while a < m:
            row = tuple(map(int, next(rows)))
            r, left, b, lo, hi, gl, gh, drift, pl, ph, log_lo = row
            assert (r, left, b) == (m, a, min(2*a, m))
            assert log_lo//SCALE == (log_lo+100)//SCALE == level-1
            assert log_lo <= SCALE*log(m) <= log_lo+100
            assert lo <= hi and 0 <= gl <= gh and max(abs(lo), abs(hi)) <= gh
            assert 0 <= pl <= ph
            stats['blocks'] += 1
            mode = 'partial'
            if b == 2*a:
                mode, result = reading(row)
                peaks[level, mode].append(result)
                stats[mode] += 1
                assert abs(drift)*a*a <= 11*k**3*m*m+3*k*k*a**3
            else:
                stats['partial'] += 1
            if m in direct:
                if k not in weights:
                    weights[k] = row_weights(k, max(root for root in direct
                                                   if 1+int(log(root)) == level))
                check_direct(row, weights[k], e)
                stats['direct'] += 1
            if m in (360, 602, 13479, 16384, 34448, 62933, 65536):
                examples.append(row)
            sign = 1 if lo > 0 else -1 if hi < 0 else 0
            if sign == 0 and gh:
                sign = refine_sign(row, k)
            if prev:
                prior, earlier = prev
                kind = 'opposite' if sign*prior < 0 else 'same' if sign*prior > 0 else 'unknown'
                signs['all', kind] += 1
                if a == 2*start:
                    signs['first', kind] += 1
                if m <= 16384:
                    signs['original', kind] += 1
                if mode != 'partial':
                    signs['complete', kind] += 1
                    signs[earlier+'-'+mode, kind] += 1
            prev = sign, mode
            a *= 2
    assert next(rows, None) is None
    assert stats['early']+stats['late']+stats['partial'] == stats['blocks']
    summary = []
    for (level, mode), data in sorted(peaks.items()):
        low, high, m, a = max(data)
        second = max(u for _, u, root, start in data if (root, start) != (m, a))
        assert second < low, (level, mode, second, low)
        summary.append((level, mode, len(data), m, a, low, high, second))
    assert not signs['all', 'unknown']
    best = max(summary, key=lambda r: r[5])
    assert best[5] > max(r[6] for r in summary if r != best)
    print(stats)
    for key in ('all','first','complete','early-early','early-late','late-late','original'):
        counts = [signs[key, s] for s in ('opposite', 'same', 'unknown')]
        print(key, *counts, 'total', sum(counts))
    print('Largest local readings by level, scaled by 10^9')
    for result in summary:
        print(*result)
    return summary, examples, signs


def table(path, header, rows, write):
    data = io.StringIO()
    data.write(header+'\n')
    csv.writer(data, lineterminator='\n').writerows(rows)
    if write:
        (DIR / path).write_text(data.getvalue())
    else:
        assert (DIR / path).read_text() == data.getvalue(), path


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scan', type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    with args.scan.open() as stream:
        summary, examples, signs = check(csv.reader(stream))
    table('neighbour-peaks.csv', 'level,mode,count,m,a,peak_lo,peak_hi,next_hi', summary, args.write)
    table('neighbour-examples.csv', FIELDS, examples, args.write)
    table('neighbour-signs.csv', 'sample,opposite,same,unknown',
          [(c, signs[c, 'opposite'], signs[c, 'same'], signs[c, 'unknown'])
           for c in sorted({c for c, _ in signs})], args.write)
