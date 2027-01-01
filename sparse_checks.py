"""Replay the tests in SPARSE.md using Python 3.10+."""
from collections import Counter
from random import Random

from divisor_periods import components, primes_through
from half_checks import verified
from periods import contenders
from sparse import Marks, Shape, band_marks, high_marks, order
from square_core import build
from square_core_checks import costs


def original(f):
    k, h, v = costs(f)
    shape = Shape(k, tuple(h), tuple(v))
    assert f.offsets == shape.x and f.gaps == shape.steps[0]
    return shape


def small():
    results = Counter()
    for b in range(1, 78):
        families = contenders(b)
        shapes = [original(f) for f in families]
        results['partitions'] += len(families)
        for p, powers in components(b, families):
            best = min(f.types for f, d in zip(shapes, powers) if d == max(powers))
            if b < 32:
                assert best <= 2
            if b == 32 and p == 17:
                assert best == 3 and len(families) == 20
                assert [f for f, d in zip(shapes, powers) if d == 289] == [Shape(7, (1,), (2, 1))]
                assert max(d for f, d in zip(shapes, powers) if f.types < 3) == 17
            for shape, power in zip(shapes, powers):
                F, P = shape.depth(p)
                expected = max(1, power//P)
                actual = 1
                for i, y in enumerate(shape.x):
                    for j, c in enumerate(shape.steps[1]):
                        if i in (j, j+1) or c % p:
                            continue
                        score = shape.score(i, j, p)
                        if score <= F:
                            continue
                        marks = high_marks(shape, i, j, p)
                        if marks is None:
                            results['unresolved triples'] += 1
                            continue
                        dest = marks.compress()
                        assert dest.score(i, j, p) == score
                        assert dest.types <= (8 if score > F+1 else 11)
                        # A change under this shift forces the desired power.
                        assert any(dest.at(y, p) != dest.at(y+q*p**(score-1), p)
                                   for q in range(1, p))
                        actual = max(actual, p**(score-F))
                        results['protected triples'] += 1
                        results['changed lists'] += (sorted(dest.h) != sorted(shape.h)
                                                     or sorted(dest.v) != sorted(shape.v))
                assert expected == actual, (b, shape, p, expected, actual)
                results['local periods'] += 1
    return results


def bridge():
    # Independent replay of the smaller-height estimates in section 4.
    checks = 0
    for k in range(72, 128):
        for p in primes_through(k):
            for r in range(72, k+1):
                P = p
                while P*p <= k*k+2*r:
                    P *= p
                assert verified(k, r, p, P), (k, r, p)
                checks += 1
    return checks


def check_bands(f, p, counter):
    F, P = f.depth(p)
    R = P//p
    r, k = f.r, f.k
    m = r//2
    if not (F and 2*r < k and max(r*r+2*r, 2*k*m-m*m+2*r, 2*k-1+2*r) < P):
        return
    # Test sibling comparisons independently of whether the prime needs them.
    index = {x % P: i for i, x in enumerate(f.x)}
    values = {}
    for a, i in index.items():
        values[a] = f.at(f.x[i], p)
    for a, i in index.items():
        for other in range(a % R, P, R):
            if other == a:
                continue
            if other not in values:
                values[other] = f.at(other, p)
            if values[a] == values[other]:
                continue
            alt = f.x[index[other]] if other in index else other
            marks = band_marks(f, i, other, p)
            dest = marks.compress()
            assert dest.types <= 15
            assert dest.at(f.x[i], p) != dest.at(alt, p)
            counter['occupied' if other in index else 'empty'] += 1
            if sorted(f.v) != sorted(dest.v) or sorted(f.h) != sorted(dest.h):
                counter['changed lists'] += 1


def examples():
    # All three children are occupied. The endpoint has a different saving.
    source = Shape(12, (), (3, 3, 1, 1, 1))
    marks = high_marks(source, 0, 11, 3)
    assert marks.points == {0, 12} and marks.edges == {11}
    dest = marks.compress()
    assert dest.v == (1, 2, 2, 2, 2)
    for shape in (source, dest):
        family = build(shape.k, shape.h, shape.v)
        assert [order(family.divisor(n), 3) for n in (0, 81, 162)] == [12, 13, 13]
    for k, a, d, i, j, p, score in [(297, 125, 26, 271, 121, 3, 15),
                                    (765, 382, 68, 698, 312, 5, 12)]:
        f = Shape(k, (a,), (d,))
        dest = high_marks(f, i, j, p).compress()
        assert dest.score(i, j, p) == score and dest.types == 2
    # Stress the structural proof with many distinct costs on both sides.
    rng = Random(44404)
    for k in (80, 297, 765, 1024):
        for _ in range(100):
            h, v, left = [], [], k
            while left:
                z = rng.randint(1, min(left, 1+int(k**0.5)))
                rng.choice((h, v)).append(z)
                left -= z
            f = Shape(k, tuple(h), tuple(v))
            for i in (0, k, rng.randint(1, k-1)):
                j = rng.choice((0, k-1, rng.randrange(k)))
                dest = Marks(f, {i}, {j}).compress()
                assert dest.types <= 8


if __name__ == '__main__':
    print('Small comparison', dict(small()), flush=True)
    print('Base powers checked', bridge(), flush=True)
    examples()
    stats = Counter()
    for k in (33, 42, 55, 73, 96, 130, 184):
        for h, v in [((2, 1), (3, 1)), ((5, 4, 2), (4, 3)), ((3, 2), (5, 3, 2, 1))]:
            for p in (2, 3, 5):
                check_bands(Shape(k, h, v), p, stats)
    assert stats['occupied'] and stats['empty'] and stats['changed lists']
    print('Band comparisons', dict(stats))
