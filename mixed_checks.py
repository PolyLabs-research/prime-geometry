"""Replay the mixed-candidate comparisons in MIXED.md.

In mixed-widths.txt a height k is followed by one width for each
split a=1,...,k-1. Raise a rows and repeat the part k-a.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path

from displaced_checks import centres
from periods import contenders, triangular
from square_core import build
from square_core_checks import costs


def example():
    """Recover the equal split from the published 190-budget data."""
    fs = contenders(189)
    target = build(18, [9], [9])
    row = Path(__file__).with_name('winning-widths.txt').read_text().splitlines()[188]
    budget, *widths = map(int, row.split())
    assert budget == 189 and len(fs) == len(widths) == 12230
    n = widths[fs.index(target)]
    assert n == 149826367704096962041731198043184299807584366365337674
    assert (n % 11, n % 23) == (3, 4)
    assert target.divisor(n) == 92160
    assert min(f.divisor(n) for f in fs if f != target) == 577024
    assert n >= 4*budget and n > 18*(2*budget-18)*92161+budget*92160
    splits = {}
    for a in range(1, 18):
        f = build(18, [a], [18-a])
        d = f.divisor(n)
        assert (d % 11 == 0) == (a > 9)
        assert (d % 23 == 0) == (a < 9)
        splits[a] = f
    return n, splits


def check_geometry():
    """Check the centre classification and price gap for every positive split."""
    count = 0
    for k in range(2, 19):
        for r in range(2, k+1):
            U, D, c = k*k+2*r-1, (k+1)**2, k-r
            for f in contenders(triangular(k)+r):
                _, h, v = costs(f)
                H, V = sum(h), sum(v)
                cs = centres(f)[:-1]
                counts = Counter(cs)
                assert [i for i, x in enumerate(cs) if x == U] == (
                    list(range(H)) if len(h) == 1 else [])
                assert [i for i, x in enumerate(cs) if x == D] == (
                    list(range(k-V, k)) if len(v) == 1 else [])
                assert cs[H:H+c] == (k*k+2*V,)*c
                z = k-counts[U]-counts[D]
                assert z >= c
                for a in range(1, r):
                    d = r-a
                    M = k*k+2*d
                    u = z-counts[M]
                    assert u >= 0
                    if V != d:
                        assert u >= c
                    elif h != [a] or v != [d]:
                        assert z >= c+min(a, d)
                    else:
                        assert z == c and u == 0
                    count += 1
    print(f'{count:,} price comparisons through height 18', flush=True)


def check(k, widths):
    b = triangular(k) + k
    families = contenders(b)
    assert len(widths) == k-1
    for a, n in enumerate(widths, 1):
        target = build(k, [a], [k-a])
        assert target in families
        d = target.divisor(n)
        assert all(f.parts == target.parts or f.divisor(n) > d
                   for f in families), (k, a, n)
        # The elementary comparison with all other partitions
        # also applies at this width and every joint-period lift.
        loss = k*(2*b-k)
        assert n >= 4*b and n > loss*(d+1) + b*d and n > loss + 2*d
    print(f'Height {k}, budget {b}, {k-1} strict wins among '
          f'{len(families):,} candidates', flush=True)
    return (k-1)*(len(families)-1)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--example', action='store_true', help='only check budget 189')
    args = parser.parse_args()
    example()
    print('Equal split at budget 189 beats all 12,229 rivals', flush=True)
    if args.example:
        raise SystemExit
    check_geometry()
    data = Path(__file__).with_name('mixed-widths.txt')
    rows = [list(map(int, line.split())) for line in data.read_text().splitlines()]
    assert [k for k, *_ in rows] == list(range(19, 25))
    count = sum(check(k, widths) for k, *widths in rows)
    assert count == 6182650
    print(f'{count:,} strict comparisons')
