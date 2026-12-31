"""Check canonical square centres and the periods of long shifted stretches."""

from collections import Counter
from csv import DictReader
from math import gcd, isqrt, lcm, prod
from pathlib import Path

from divisor_periods import components, primes_through
from periods import contenders, exponent, triangular
from square_core import build
from square_core_checks import costs


def centres(f):
    """Count a repeat at its boundary. The terminal offset is included."""
    k, _, v = costs(f)
    return tuple(x+(i+sum(i+d >= k for d in v))**2 for i, x in enumerate(f.offsets))


def reconstruct(histogram):
    """Recover the two cost lists from unordered canonical centres."""
    k = sum(histogram.values())-1
    cut = (k+1)**2
    ordered = (sorted((b for b in histogram.elements() if b < cut), reverse=True)
               + sorted(b for b in histogram.elements() if b >= cut))
    v = []
    last = 0
    for i, b in enumerate(ordered):
        shift = isqrt(b)-k
        assert shift >= last
        v.extend([k-i]*(shift-last))
        last = shift
    assert all(v)
    upper = [b-(isqrt(b)**2)-2*sum(d for d in v if i+d < k)
             for i, b in enumerate(ordered)]
    assert upper[-1] == 0
    h = []
    for i in range(1, k+1):
        count, remainder = divmod(upper[i-1]-upper[i], 2*i-1)
        assert remainder == 0 and count >= 0
        h.extend([i]*count)
    return k, h, v


def check_geometry(f):
    k, h, v = costs(f)
    sequence = centres(f)
    assert reconstruct(Counter(sequence)) == (k, h, v)
    assert build(k, h, v) == f
    for i, b in enumerate(sequence):
        shift = sum(i+d >= k for d in v)
        assert isqrt(b) == k+shift
        u = sum(2*a-1 for a in h if a > i)
        assert b == (k+shift)**2 + u + 2*sum(d for d in v if i+d < k)
        assert (b == (k+1)**2) == (len(v) == 1 and i+v[0] >= k)
        if shift == 1:
            assert b == (k+1)**2 + 2*sum(v[1:])
    return bool(v and 2*v[0] > k)


def lower_bound(k):
    """The asymptotic forced factor in the last columns, not a small-k rule."""
    middle = (k+1)//2
    return lcm(*range(1, middle+1))**2 * prod(p for p in primes_through(2*k-1) if p > middle)


def survey():
    for name in ('losses.csv', 'losses-extension.csv', 'losses-range.csv'):
        with Path(__file__).with_name(name).open(newline='') as stream:
            for row in DictReader(stream):
                yield int(row['budget']), int(row['period']), int(row['joint'])


def report():
    total = large = tested = end = 0
    lost = []
    for b, period, joint in survey():
        tested += 1
        assert b == tested
        k = exponent(b)
        r = b-triangular(k)
        fs = contenders(b)
        total += len(fs)
        subset = [f for f in fs if check_geometry(f)]
        if not subset:
            continue
        large += len(subset)
        assert len({f.offsets for f in subset}) == len(subset)
        tables = dict(components(b, subset))
        local = [prod(values) for values in zip(*tables.values())] if tables else [1]*len(subset)
        combined = lcm(*local)
        assert joint % combined == 0
        for f, t in zip(subset, local):
            if period % t:
                lost.append((b, costs(f), t//gcd(t, period)))
        if k >= 7 and k-r <= 2:
            pure = subset.index(build(k, [], [r]))
            assert local[pure] % lower_bound(k) == 0
            assert period % local[pure] == 0
            end += 1
        if b in (117, 187, 188, 189):
            count = sum(1 for p in primes_through(2*b) if joint % p == 0)
            full = sum(1 for p in tables if (joint//combined) % p != 0)
            print(f'{b}: {len(subset):,} of {len(fs):,} candidates, '
                  f'full exponent at {full} of {count} primes')
    assert tested == 190 and end == 36
    assert lost == [(9, (3, [1], [2]), 7)], lost
    print(f'Recovered all {total:,} candidates from centre counts at {tested} budgets.')
    print(f'Checked {large:,} candidates with a repeat above half height.')
    print('Only missing factor in that subset:', lost)
    print(f'Bound divides the single-repeat period and that divides the winning period in {end} end cases.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without optimisation to enable checks.')
    report()
