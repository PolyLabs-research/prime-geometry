"""Check all terminal splits with two raises and a single repeat.

Each row of double-widths.txt is k, a, b, d, n. Raise a and b rows,
repeat part d and evaluate at width n. Equal raises are allowed.
"""

from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from math import gcd, prod
from pathlib import Path

from displaced_checks import centres
from divisor_periods import primes_through
from periods import contenders, triangular
from square_core import build
from square_core_checks import costs


def example():
    """Two divisibility exclusions at 252, and how well one can do."""
    n = 2320723323423534803333591786517719908334
    assert n % 35 == 19
    splits = {(a, b): build(21, [a, b], [21-a-b]) for a in range(1, 11)
              for b in range(a, 21-a)}
    values = {s: f.divisor(n) for s, f in splits.items()}
    assert len(values) == 100
    assert all(gcd(values[s], 35) == gcd(f.divisor(19), 35) for s, f in splits.items())
    assert Counter(gcd(v, 35) for v in values.values()) == {35: 66, 5: 25, 7: 8, 1: 1}
    assert values[5, 11] == 4096 and values[5, 14] == 140800
    assert sorted(values.values())[:2] == [4096, 140800]
    all_values = [f.divisor(n) for f in contenders(252)]
    assert len(all_values) == 35002 and sorted(all_values)[:2] == [4096, 16384]
    assert sum(gcd(v, 35) == 1 for v in all_values) == 1179
    # With fewer than 92 hit lists, at least 9 survive before omissions.
    target = splits[5, 11]
    for q in primes_through(504):
        hits = Counter(x for f in splits.values() for x in {v % q for v in f.offsets})
        for j, count in hits.items():
            if count >= 92 and target.divisor(j) % q:
                assert sum(f.divisor(j) % q != 0 for f in splits.values()) >= 9
    print('252 twos, split (5,11,5). Best single exclusion leaves 9 of 100. '
          'Together 5 and 7 leave 1. Overall 4,096 wins against 16,384.', flush=True)


def geometry():
    """Compare every two-raise, one-repeat target with all its rivals."""
    count = 0
    for k in range(3, 13):
        for r in range(3, k+1):
            c, A, D = k-r, k*k+2*r-2, (k+1)**2
            fs = contenders(triangular(k)+r)
            data = [(f, costs(f)[1:], centres(f)[:-1]) for f in fs]
            for a in range(1, (r-1)//2+1):
                for b in range(a, r-a):
                    d = r-a-b
                    B, M = k*k+2*r-2*a-1, k*k+2*d
                    target = build(k, [a, b], [d])
                    assert target in fs
                    assert centres(target)[:-1] == (
                        (A,)*a + (B,)*(b-a) + (M,)*(a+c) + (D,)*d)
                    x = target.offsets
                    # delta*k = m, epsilon*k = m/16
                    m = min(a, d)
                    for f, (h, v), cs in data:
                        if f == target:
                            continue
                        count += 1
                        na, nb, nm, nd = (cs.count(q) for q in (A, B, M, D))
                        z = k-na-nb-nm-nd
                        if len(h) == 2:
                            upper = range(h[0])
                        elif h == [1]:
                            upper = range(1, k-max(v, default=0))
                        else:
                            upper = range(0)
                        assert [i for i, q in enumerate(cs) if q == A] == list(upper)
                        assert nd == (v[0] if len(v) == 1 else 0)
                        assert cs[k-nd:] == (D,)*nd
                        if B in cs[b:]:
                            assert z >= a
                        if nb and z < a:
                            assert na+nb <= b

                        F = (a-na) + 2*(b-na-nb) + (d-nd)
                        assert F == nb+3*(nm+z)+2*nd - ((b-a)+3*(a+c)+2*d)
                        if 8*z < m and 16*(na-a) <= m and 16*(nd-d) <= m:
                            assert 16*(na+nb-b) <= m and nm > 0
                            if not na or not nd:
                                assert 16*F >= 13*m

                        assert bool(na and nm and nd) == (len(h) == 2 and v == [d])
                        if na and nm and nd:
                            u, w = h
                            assert u+w == a+b and u != a and not nb
                            assert z == w-u
                            N = z+abs(u-a)
                            assert F == u-a+2*z and F >= N
                            lo, hi = min(a, u), max(b, w)
                            assert a-N <= lo < hi <= a+2*N
                            assert f.offsets[:lo] == x[:lo] and f.offsets[hi:] == x[hi:]
                            if u > a:
                                y = A-a*a
                                assert f.offsets[a] == y and x[a-1] > y > x[a]
                            else:
                                y = A-(u+1)**2+2
                                assert f.offsets[u] == y and x[u] > y > x[u+1]
                            assert y not in x
    print(f'{count:,} geometry comparisons through height 12', flush=True)


def exceeds(offsets, u, limit):
    """A prefix lower bound on the divisor. See the omission formula.

    The gcd of all prefix products omitting one neighbouring pair divides
    the full divisor. Indeed a full omission removes at most a neighbouring
    pair from this prefix, and each u[x] divides n-x. On extending, either
    keep the new entry or omit the new last pair.
    """
    g, before = 1, 1
    x = offsets[0]
    for y in offsets[1:]:
        g = gcd(g*u[y], before)
        if g > limit:
            return True
        before *= u[x]
        x = y
    return False


def check(rows):
    k = rows[0][0]
    budget = triangular(k)+k
    families = contenders(budget)
    # The cap affects speed only. Every unresolved case is compared exactly.
    cap = prod(primes_through(53))*2**6*3**4*5**2*7
    for _, a, b, d, n in rows:
        target = build(k, [a, b], [d])
        assert target in families
        value = target.divisor(n)
        u = [gcd(n-x, cap) for x in range(2*budget+1)]
        for rival in families:
            if rival.parts == target.parts or exceeds(rival.offsets, u, value):
                continue
            assert rival.divisor(n) > value, (k, a, b, d, rival.parts)
        # This width and all later repeats beat every lower degree as
        # well as all other leading candidates.
        loss = k*(2*budget-k)
        assert n >= 4*budget and n > loss*(value+1) + budget*value
        assert n > loss + 2*value
    print(f'Height {k}, budget {budget}, {len(rows)} strict wins '
          f'among {len(families):,} candidates', flush=True)
    return len(rows)*(len(families)-1)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--example', action='store_true', help='only check 252 twos')
    args = parser.parse_args()
    example()
    if args.example:
        raise SystemExit
    geometry()
    data = Path(__file__).with_name('double-widths.txt')
    rows = [tuple(map(int, line.split())) for line in data.read_text().splitlines()]
    heights = range(19, 25)
    expected = [(k, a, b, k-a-b) for k in heights for a in range(1, k)
                for b in range(a, k-a)]
    assert [r[:4] for r in rows] == expected
    groups = [[r for r in rows if r[0] == k] for k in reversed(heights)]
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        count = sum(pool.map(check, groups))
    print(f'{len(rows)} strict wins, {count:,} rival comparisons')
