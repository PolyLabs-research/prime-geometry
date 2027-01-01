"""Verify the winning candidates at budget 54. See WINNERS.md.

Only the supplied witness widths are needed. All comparisons are exact,
including the tests for infinitely many subsequent widths.
"""
import csv
from collections import Counter
from math import isqrt, prod
from pathlib import Path

from divisor_periods import joint_period, prime_part, primes_through
from elimination import period
from growth import exponent, family_max, witness
from period_checks import raw_column
from periods import contenders, triangular
from quasi import _multiply, evaluate, positive_from
from sparse_checks import original
from square_core import build

HERE = Path(__file__).resolve().parent
B = 54
A = build(9, (1, 2, 3), (1, 2))
D = build(9, (1, 2), (1, 2, 3))
TIE = build(9, (1, 2, 3), (1, 1, 1))


def certificate_rows():
    with (HERE/'winners-54.csv').open(newline='') as src:
        for row in csv.DictReader(src):
            h = tuple(map(int, row['raises'].split()))
            v = tuple(map(int, row['repeats'].split()))
            assert sum(h)+sum(v) == 9 and all(a > 0 for a in h+v)
            assert len(set(h))+len(set(v)) == int(row['types'])
            yield (build(9, h, v), int(row['width']),
                   int(row['divisor']), int(row['next_divisor']))


def all_winners(fs):
    """Each winner beats every other leading list and all smaller degrees."""
    page = (HERE/'winners-54.html').read_text()
    embedded = page.split('<script type="text/plain" id="certificates">')[1].split('</script>')[0]
    assert embedded == (HERE/'winners-54.csv').read_text()
    seen = set()
    widths = []
    for target, n, d, e in certificate_rows():
        assert target not in seen and target in fs
        seen.add(target)
        widths.append(n)
        # Recompute the numerator and divisor via the original columns.
        data = [raw_column(f.parts, n) for f in fs]
        assert all((evaluate(f.numerator, n), f.divisor(n)) == pair
                   for f, pair in zip(fs, data))
        at = fs.index(target)
        assert data[at][1] == d < e == min(q for i, (_, q) in enumerate(data) if i != at)
        assert all(data[at][0]*q > d*raw for i, (raw, q) in enumerate(data) if i != at)
        assert family_max(n, target.parts) == target.period(n)
        # Both sufficient inequalities persist as n increases with d,e fixed.
        if target in (A, D):
            assert n == (149 if target == A else 256)
            strict_progression(n, target, fs)
        else:
            assert e*(n-891) > d*(n+B) and n-891 > 2*d
    assert seen == set(fs) and len(set(widths)) == len(fs)
    print(f'{len(fs)} distinct strict winners. Largest supplied width {max(widths):,}.')


def joint_check(fs, kept):
    """A shorter repeat of either minimum would survive some U/p shift."""
    with (HERE/'losses.csv').open(newline='') as src:
        row = next(r for r in csv.DictReader(src) if int(r['budget']) == B)
    U = int(row['joint'])
    assert joint_period(B, fs) == U == joint_period(B, kept) and U % 2 == 0
    saved = dict(tuple(map(int, pair.split('='))) for pair in row['nonzero_witnesses'].split())
    factors = [p for p in primes_through(2*B) if U % p == 0]
    assert prod(prime_part(U, p) for p in factors) == U
    for p in factors:
        n = saved.get(p, 0)
        vals = [[f.divisor(x) for f in fs] for x in (n, n+U//p)]
        for family in (fs, kept):
            group = set(family)
            a, b = [min(d for f, d in zip(fs, ds) if f in group) for ds in vals]
            assert a != b, (p, n, a, b)
    print(f'Same shortest period for both minima and formulas, {len(factors)} shifts each. U = {U}')


def lower_bounds(odd):
    """For each smaller degree yield (guaranteed divisor, upper polynomial)."""
    def raw(x, size):
        poly = (1,)
        for offset in [x[1]-size]+x[2:]:
            poly = _multiply(poly, offset)
        return poly+(0,)*(10-len(poly))

    for t in range(1, 9):
        ordinary = raw([t*t-i*i for i in range(t+1)], B-triangular(t-1))
        if odd and t == 8:
            yield 4, ordinary
            smallest = (12, 10, 8, 6, 4, 3, 2, 1, 0)
            x = [(2*i+1)*s + 2*sum(smallest[i+1:]) for i, s in enumerate(smallest)]
            assert x == [80, 78, 72, 62, 48, 39, 28, 15, 0]
            yield 2, raw(x, B-sum(smallest[1:]))
        else:
            yield 1, ordinary


def strict_progression(n, target, group):
    """Cross-multiply, then certify positivity in every degree of n + x."""
    d = target.divisor(n)
    rivals = [(f.divisor(n), f.numerator) for f in group if f != target]
    rivals.extend(lower_bounds(n % 2))
    for e, poly in rivals:
        diff = [e*x-d*y for x, y in zip(target.numerator, poly)]
        assert positive_from(diff) <= n, (n, target.parts, e, poly)
    word = witness(n, B, target.parts)
    assert period(word, n, B) == target.period(n)
    return target.period(n)


def examples(fs, kept):
    # The five-type lists only fit at widths above their first offsets.
    for n in range(min(A.offsets[0], D.offsets[0])+1, 109):
        assert max(f.period(n) for f in kept if n > f.offsets[0]) > max(
            f.period(n) for f in (A, D) if n > f.offsets[0])
    assert A.gaps == TIE.gaps and [(a, b) for a, b in zip(A.offsets, TIE.offsets)
                                    if a != b] == [(21, 23)]
    assert {f for f in fs if f.divisor(109) == 4} == {A, TIE}
    assert all(min(A.divisor(n), D.divisor(n)) >= min(f.divisor(n) for f in kept)
               for n in range(109, 149))
    for n, target, expected, closest in (
            (109, A, 221389580948332, 216371448404954),
            (149, A, 31507293997913324, 21162455273182730),
            (256, D, 13014696338979739643, 9556446028774798303)):
        runner = max(kept, key=lambda f: f.period(n))
        assert target.divisor(n) == min(f.divisor(n) for f in fs)
        assert runner.divisor(n) == min(f.divisor(n) for f in kept)
        assert strict_progression(n, target, fs) == expected
        assert strict_progression(n, runner, kept) == closest
        assert expected > closest
        print(f'At {n}, {expected:,} vs {closest:,} turns, divisors '
              f'{target.divisor(n)} and {runner.divisor(n)}.')


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    for b in range(1, B+1):
        k = exponent(b)
        r = b-triangular(k)
        fs = contenders(b)
        assert max(original(f).types for f in fs) == isqrt(4*r+3)-1
        assert (r >= 9) == (b == B)
    kept = [f for f in fs if original(f).types <= 4]
    assert set(fs)-set(kept) == {A, D}
    assert Counter(original(f).types for f in fs) == {1: 6, 2: 78, 3: 160, 4: 54, 5: 2}
    assert len(fs) == len({f.numerator for f in fs}) == 300
    examples(fs, kept)
    joint_check(fs, kept)
    all_winners(fs)


if __name__ == '__main__':
    main()
