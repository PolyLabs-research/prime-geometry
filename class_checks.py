"""Verify the complete high-width scan and its class 17 cross-check.

With no arguments check class-endpoint.csv. Supply fresh class_endpoint.cpp
output to compare it with the saved data, or add --write to refresh it.
All CSV endpoints are integers in billionths. Percentages use S = m log² m.
"""
import argparse
from pathlib import Path

from common_checks import HALF, absolute, add, interval, overlap, percent, save, scale, target
from mix_checks import UNIT, check_logs, load
from upper_checks import widths

ROOT = Path(__file__).parent
DATA = ROOT/'class-endpoint.csv'
FIELDS = 'm u coeff V theta_lo theta_hi alt_lo alt_hi half_lo half_hi'.split()
FIXED = 1 << 58


def unround(row, key, below, above):
    """Possible fixed-point centers x before printing [x-below, x+above].

    The lower CSV endpoint rounds down and the upper rounds up. Invert
    both operations with integer arithmetic, including negative centers.
    """
    a, b = interval(row, key)
    lo = max(-((-a*FIXED)//UNIT)+below, (b-1)*FIXED//UNIT+1-above)
    hi = min(((a+1)*FIXED-1)//UNIT+below, b*FIXED//UNIT-above)
    assert lo <= hi, (row['m'], row['u'], key)
    return lo, hi


def check(sample, rows, half):
    m, a, e = (sample[k] for k in 'mae')
    w = widths(sample)
    assert [(r['u'], r['coeff']) for r in rows] == sorted(
        (u, c) for u, c in w.items() if u >= a*e)
    V = m*m//(a*e)
    assert sample['rows'] == V < 2**37 and sum(map(abs, w.values())) < 2**21
    # The scan charges all primes through V for both one-sided bounds.
    radius = 150*sample['primes']
    theta = interval(rows[0], 'theta')
    lo, hi = unround(rows[0], 'theta', 0, radius)
    for row in rows:
        assert row['m'] == m and row['V'] == V and interval(row, 'theta') == theta
        c = row['coeff']
        alt = unround(row, 'alt', 0, radius)
        spread = abs(c)*radius
        h = unround(row, 'half', spread, spread)
        # Reverse c*(theta - 2*alt) and intersect the allowed theta
        # ranges across all widths. Each width uses the same endpoint.
        l, r = scale(h, 1 if c > 0 else -1)
        delta = -((-l)//abs(c)), r//abs(c)
        assert delta[0] <= delta[1]
        x, y = add([delta, scale(alt, 2)])
        lo, hi = max(lo, x), min(hi, y)
        assert lo <= hi, (m, row['u'])

    # The earlier scan split at j=m and rounded the two parts separately.
    u = 2**17
    assert [v for v in w if v & -v == u] == [u]
    witness = next(r for r in rows if r['u'] == u)
    assert witness['coeff'] == 24576
    old, = (r for r in half if r['m'] == m and r['k'] == 17)
    split = add([interval(old, 'large'), interval(old, 'small')])
    direct = interval(witness, 'half')
    overlap(direct, split)
    assert direct[0]-split[0] in (0, 1) and split[1]-direct[1] in (0, 1)

    s = target(m)
    print(f'm={m:,}  V={V:,}  {len(rows):,} active widths at or above {a*e:,}')
    print(f'  Signed terms at u={u:,} with coefficient {w[u]:,}, as percentages of S')
    twice = scale(interval(witness, 'alt'), 2)
    endpoint, alternating = scale(theta, w[u]), scale(twice, w[u])
    print('  E(V) =', percent(theta, s, 8), '  2 alt =', percent(twice, s, 8))
    print('  c E(V) =', percent(endpoint, s, 6), '  2 c alt =', percent(alternating, s, 6),
          '  H_u =', percent(direct, s, 6))
    doubled = scale(s, 2)
    print('  -c E(V)/2 =', percent(scale(endpoint, -1), doubled, 6),
          '  c alt =', percent(alternating, doubled, 6),
          '  -H_u/2 =', percent(scale(direct, -1), doubled, 6))
    print('  All high widths as percentages of S       signed    width L1     class L1')
    for label, key, factor in [('c E(V)', 'theta', 1), ('2 c alt', 'alt', 2), ('H_u', 'half', 1)]:
        parts = [scale(interval(r, key), factor*(1 if key == 'half' else r['coeff']))
                 for r in rows]
        groups = {}
        for row, part in zip(rows, parts):
            k = row['u'] & -row['u']
            groups[k] = add([groups.get(k, (0, 0)), part])
        costs = add(parts), add(map(absolute, parts)), add(map(absolute, groups.values()))
        print(f'  {label:36}', *(f'{percent(v, s, 5):>12}' for v in costs))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scan', type=Path, nargs='?')
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    if args.write and not args.scan:
        parser.error('Supply fresh scanner output with --write.')
    check_logs()
    rows = load(args.scan or DATA)
    samples, half = load(ROOT/'mix-examples.csv'), load(HALF)
    assert [s['m'] for s in samples] == [69694507, 87931248]
    assert list(rows[0]) == FIELDS and [r['m'] for r in rows] == sorted(r['m'] for r in rows)
    assert {r['m'] for r in rows} == {s['m'] for s in samples}
    for sample in samples:
        check(sample, [r for r in rows if r['m'] == sample['m']], half)
    if args.write:
        save(DATA, rows)
    if args.scan:
        assert args.scan.read_bytes() == DATA.read_bytes()


if __name__ == '__main__':
    main()
