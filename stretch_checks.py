"""Check the stretch scan against every complete group in the neighbouring-band scan."""

import argparse
import csv
from collections import Counter, defaultdict
from itertools import accumulate, groupby
from math import fsum, log
from pathlib import Path

from dyadic_checks import SCALE, check_log_constants
from first_checks import theta_errors
from interval_overlap import row_weights
from neighbour_checks import FIELDS, LAST, inside, reading, table

HEADER = 'm,a,runs,abs_lo,abs_hi,signed_lo,signed_hi,log_lo,pair_lo,pair_hi'


def magnitude(lo, hi):
    assert lo <= hi
    return max(0, lo, -hi), max(hi, -lo)


def ratio(bounds, m, log_lo, power=1):
    """Outward bounds, scaled by 10^9, after division by m log(m)^power."""
    low, high = bounds
    assert 0 <= low <= high
    return (low*SCALE**power//(m*(log_lo+100)**power),
            -((-high*SCALE**power)//(m*log_lo**power)))


def direct(row, w, e):
    """Use integer prefixes and direct differences of floating-point densities."""
    m, a, count, al, ah, sl, sh, _, pl, ph = row
    edges = [m*m//q for q in range(a, 2*a+1)]
    sizes = [x-y for x, y in zip(edges, edges[1:])]
    length = sum(sizes)
    drift = sum(size*w[q] for q, size in enumerate(sizes, a))
    prefix = list(accumulate(size*(w[q]*length-drift) for q, size in enumerate(sizes, a)))
    assert prefix[-1] == 0
    if (m, a) == (9986, 4800):
        # The zero separates two positive stretches. It consumes no pairing slot.
        assert prefix[6718-a:6721-a] == [1054578, 0, 399742] and count == 24
    density = [(e[x]-e[y])/(x-y) for x, y in zip(edges, edges[1:])]
    terms = [p/length*(u-v) for p, u, v in zip(prefix, density, density[1:])]
    runs, segments = [], []
    for sign, indices in groupby(range(a-1), lambda i: (prefix[i] > 0)-(prefix[i] < 0)):
        if sign:
            ix = list(indices)
            segments.append((a+ix[0], a+ix[-1], sign))
            runs.append(fsum(terms[i] for i in ix))
    assert len(runs) == count
    inside(fsum(terms), sl, sh)
    inside(fsum(map(abs, runs)), al, ah)
    inside(fsum(abs(fsum(runs[i:i+2])) for i in range(0, len(runs), 2)), pl, ph)
    return segments


def check(neighbours, stretches, first, last):
    sample = (set(range(2, 1097)) | {9986, 13479, 16384, 65536} if first == 2 else
              {65537, 98121, 100000, 131071, 131072})
    e = theta_errors(max(m*m//a for m in sample for a in starts(m)
                         if a*a >= (5*(1+int(log(m)))-1)*m))
    weights = {}
    peaks = defaultdict(list)
    stats = Counter()
    exceptions = []
    for m in range(first, last+1):
        level = 1+int(log(m))
        k = 5*level-1
        total = [0, 0]
        unpaired = [0, 0]
        for a in starts(m):
            old = tuple(map(int, next(neighbours)))
            assert old[:3] == (m, a, min(m, 2*a))
            lg = old[-1]
            assert lg//SCALE == (lg+100)//SCALE == level-1
            assert lg <= SCALE*log(m) <= lg+100
            if 2*a > m:
                continue
            mode, (lo, hi, _, _) = reading(old)
            stats[mode] += 1
            if mode == 'early':
                cost = magnitude(*old[3:5])
                before = cost
                assert ratio(cost, m, lg) == (lo, hi)
                peaks['early'].append((lo, hi, m, a))
            else:
                row = tuple(map(int, next(stretches)))
                root, start, count, al, ah, sl, sh, log_lo, pl, ph = row
                assert (root, start, log_lo) == (m, a, lg)
                assert 0 <= count < a and 0 <= al <= ah and 0 <= pl <= ph
                stats['stretches'] += count
                # Each enclosure must be consistent with |J| <= paired <= separate.
                signed = magnitude(sl, sh)
                assert signed[0] <= ph and max(pl, signed[0]) <= ah
                if count <= 2:
                    assert pl <= signed[1]
                if count <= 1:
                    assert al <= signed[1]
                jl, jh = ratio(signed, m, lg)
                assert max(jl, lo) <= min(jh, hi), (m, a)
                cost = pl, ph
                before = al, ah
                separate = ratio(before, m, lg)
                paired = ratio(cost, m, lg)
                peaks['separate'].append((*separate, m, a))
                peaks['paired'].append((*paired, m, a))
                peaks['signed'].append((jl, jh, m, a))
                if count > 2:
                    peaks['separate_3plus'].append((*separate, m, a))
                    peaks['paired_3plus'].append((*paired, m, a))
                segments = None
                if m in sample:
                    if k not in weights:
                        weights[k] = row_weights(k, max(x for x in sample if int(log(x))+1 == level))
                    segments = direct(row, weights[k], e)
                    stats['direct'] += 1
                if (m, a) == (602, 210):
                    assert count == 2
                if a == 210:
                    assert m in sample and count == 2
                    stats['crossing_at_'+str(segments[1][0])] += 1
                if al > m*(lg+100):
                    assert a == 210 and segments == [(210, 308, 1), (309, 418, -1)]
                    exceptions.append((m, a, count, segments[1][0], *separate, *paired, sl, sh))
                else:
                    assert ah <= m*lg, ('ambiguous comparison', m, a)
            assert cost[1] <= m*lg
            for j in (0, 1):
                total[j] += cost[j]
                unpaired[j] += before[j]
        if max(total[1], unpaired[1]):
            peaks['total_separate'].append((*ratio(unpaired, m, lg, power=2), m, ''))
            peaks['total_paired'].append((*ratio(total, m, lg, power=2), m, ''))
    summary = []
    for key, entries in peaks.items():
        low, high, m, a = max(entries)
        other = max(u for _, u, r, q in entries if (r, q) != (m, a))
        assert other < low
        summary.append((first, last, key, len(entries), m, a, low, high, other))
    # The paired maximum already equals the unavoidable signed reading:
    # this group has only two stretches. Strict separation from all others
    # proves finite optimality among regroupings of these same subtotals.
    if first == 2:
        assert max(peaks['paired'])[2:] == max(peaks['signed'])[2:] == (602, 210)
        assert max(u for _, u, _, _ in peaks['early']) < max(peaks['signed'])[0]
        assert len(exceptions) == 12 and stats['late'] == 224124
    print(stats)
    print(*summary, sep='\n')
    print('Above one before pairing', [r[0] for r in exceptions])
    return summary, exceptions


def starts(m):
    a = 15*(1+int(log(m)))
    while a < m:
        yield a
        a *= 2


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('neighbours', type=Path)
    p.add_argument('stretches', type=Path)
    p.add_argument('--write', action='store_true')
    args = p.parse_args()
    with args.neighbours.open() as n, args.stretches.open() as s:
        neighbours, stretches = csv.reader(n), csv.reader(s)
        assert next(neighbours) == FIELDS.split(',')
        assert next(stretches) == HEADER.split(',')
        check_log_constants()
        peaks, exceptions = check(neighbours, stretches, 2, LAST)
        extra, extra_exceptions = check(neighbours, stretches, LAST+1, 2*LAST)
        assert next(neighbours, None) is None and next(stretches, None) is None
        assert not extra_exceptions
        best = next(r[6] for r in peaks if r[2] == 'signed')
        assert all(r[7] < best for r in extra if r[2] in ('early', 'paired'))
    table('stretch-peaks.csv', 'first,last,reading,count,m,a,peak_lo,peak_hi,next_hi',
          peaks+extra, args.write)
    table('stretch-exceptions.csv',
          'm,a,runs,crossing,separate_lo,separate_hi,paired_lo,paired_hi,signed_lo,signed_hi',
          exceptions, args.write)
