"""Check all terminal splits with two raises and two repeats.

Each row of paired-widths.txt is k, a, b, d, e, n. Raise a and b rows,
repeat parts d and e, then evaluate at width n. Either list may have ties.
"""

from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from math import gcd, prod
from pathlib import Path

from displaced_checks import centres
from divisor_periods import primes_through
from double_checks import exceeds
from paired_example import examples
from periods import contenders, triangular
from square_core import build
from square_core_checks import costs


def geometry():
    """Compare each target with two raises and two repeats to every rival."""
    count = 0
    for k in range(4, 14):
        for r in range(4, k+1):
            c, K = k-r, k*k+2*r
            A, D = K-2, (k+2)**2
            fs = contenders(triangular(k)+r)
            data = [(f, costs(f)[1:], centres(f)[:-1]) for f in fs]
            splits = [(a, H-a, r-H-e, e) for H in range(2, r-1)
                      for a in range(1, H//2+1) for e in range(1, (r-H)//2+1)]
            for a, b, d, e in splits:
                B, M, C = K-2*a-1, k*k+2*(d+e), (k+1)**2+2*e
                t, s = k-d, k-e
                target = build(k, [a, b], [d, e])
                assert target in fs
                x, xs = target.offsets, centres(target)[:-1]
                assert xs == ((A,)*a + (B,)*(b-a) + (M,)*(a+e+c)
                              + (C,)*(d-e) + (D,)*e)
                assert x == tuple(q-(i+(i >= t)+(i >= s))**2
                                  for i, q in enumerate(xs)) + (0,)
                probe = k-d+1 if d > e else k-d
                sample = (a-1, a, b, probe, k-1)
                # delta*k = m, epsilon*k = m/16
                m = min(a, e)
                for f, (h, v), cs in data:
                    if f == target:
                        continue
                    count += 1
                    assert any(f.offsets[i] != x[i] for i in sample)
                    na, nb, nm, nc, nd = (cs.count(q) for q in (A, B, M, C, D))
                    z = k-na-nb-nm-nc-nd
                    w, ell = (v+[0, 0])[:2]
                    if len(h) == 2:
                        upper = range(h[0])
                    elif h == [1]:
                        upper = range(1, k-w)
                    else:
                        upper = range(0)
                    assert [i for i, q in enumerate(cs) if q == A] == list(upper)
                    if B in cs[b:]:
                        assert z >= a
                    if nb and z < a:
                        assert na+nb <= b

                    middle = range(k-w, k-ell) if sum(v[1:]) == e else range(0)
                    assert [i for i, q in enumerate(cs) if q == C] == list(middle)
                    assert nd == (ell if len(v) == 2 else 0)
                    assert cs[k-nd:] == (D,)*nd and nc+nd <= w
                    if 16*(nc+nd-d) > m and 16*(nd-e) <= m:
                        assert nc and 16*(t-middle.start) > m and middle.stop >= s

                    F = (a-na) + 4*(b-na-nb) + 2*(d-nc-nd) + (e-nd)
                    price = nb+5*(nm+z)+3*nc+2*nd
                    assert F == price - ((b-a)+5*(a+e+c)+3*(d-e)+2*e)
                    assert F >= -8*k
                    if 8*z < m and 16*max(na-a, nc+nd-d, nd-e) <= m:
                        assert 16*(na+nb-b) <= m and nm > 0
                        if not na or not nd:
                            assert 16*F >= 9*m

                    assert bool(na and nm and nd) == (
                        len(h) == len(v) == 2 and sum(h) == a+b)
                    if not (na and nm and nd):
                        continue
                    u, v2 = h
                    assert u+v2 == a+b and w+ell == d+e
                    assert nb == (b-a if u == a else 0)
                    assert nc == (d-e if ell == e else 0)
                    left = v2-u if u != a else 0
                    right = w-ell if ell != e else 0
                    assert z == left+right
                    nl, nr = left+abs(u-a), right+abs(ell-e)
                    assert F == 3*(u-a)+4*left+(ell-e)+2*right
                    assert F >= nl+nr > 0

                    # Check both intervals even when both pairs change.
                    spans = []
                    if u != a:
                        lo, hi = min(a, u), max(b, v2)
                        assert a-nl <= lo < hi <= a+2*nl and hi-lo <= 2*nl
                        spans.append((lo, hi))
                        if u > a:
                            y = A-a*a
                            assert f.offsets[a] == y and x[a-1] > y > x[a]
                        else:
                            y = A-(u+1)**2+2
                            assert f.offsets[u] == y and x[u] > y > x[u+1]
                        assert y not in x
                    if ell != e:
                        lo, hi = min(t, k-w), max(s, k-ell)
                        assert s-2*nr <= lo < hi <= s+nr and hi-lo <= 2*nr
                        spans.append((lo, hi))
                        if ell > e:
                            y = x[s-1]+2
                            assert f.offsets[s-1] == y and x[s-2] > y > x[s-1]
                        else:
                            i = k-ell-1
                            y = x[i]-2
                            assert f.offsets[i] == y and x[i] > y > x[i+1]
                        assert y not in x
                    end = 0
                    for lo, hi in spans:
                        assert end <= lo
                        assert f.offsets[end:lo] == x[end:lo] and cs[end:lo] == xs[end:lo]
                        end = hi
                    assert f.offsets[end:] == x[end:] and cs[end:] == xs[end:]
    print(f'{count:,} geometry comparisons through height 13', flush=True)


def check(rows):
    k = rows[0][0]
    budget = triangular(k)+k
    families = contenders(budget)
    # The cap affects speed only. Every unresolved case is compared exactly.
    cap = prod(primes_through(53))*2**6*3**4*5**2*7
    parts = {f.parts for f in families}
    for _, a, b, d, e, n in rows:
        target = build(k, [a, b], [d, e])
        assert target.parts in parts
        value = target.divisor(n)
        u = [gcd(n-x, cap) for x in range(2*budget+1)]
        for rival in families:
            if rival.parts == target.parts or exceeds(rival.offsets, u, value):
                continue
            assert rival.divisor(n) > value, (k, a, b, d, e, rival.parts)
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
    args = parser.parse_args()
    examples()
    geometry()
    data = Path(__file__).with_name('paired-widths.txt')
    rows = [tuple(map(int, line.split())) for line in data.read_text().splitlines()]
    heights = range(19, 25)
    expected = [(k, a, b, d, k-a-b-d) for k in heights for a in range(1, k)
                for b in range(a, k-a-1) for d in range((k-a-b+1)//2, k-a-b)]
    assert [r[:5] for r in rows] == expected
    groups = [[r for r in rows if r[0] == k] for k in reversed(heights)]
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        count = sum(pool.map(check, groups))
    print(f'{len(rows)} strict wins, {count:,} rival comparisons')
