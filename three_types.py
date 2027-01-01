"""Find the first loss when only three cost types are kept. See TYPES.md.

The search bounds the possible losses. The separate argument in TYPES.md
rules out three-type witnesses at the top score in the final ten budgets.
"""
from collections import Counter

from cutoff_search import distances, shapes
from divisor_periods import primes_through
from half_checks import exponent, geometry, verified
from sparse import Shape, order
from square_core import build


def base(k, r, p, P):
    """Look for the base power using one arbitrary cost and unit fillers."""
    if verified(k, r, p, P):
        return True
    R = P//p
    for cost in range(r+1):
        for ones in range(r-cost+1):
            for a, d in ((cost, 0), (0, cost)):
                x, g = geometry(k, r, a, ones, d)
                groups = Counter(y % R for y in x)
                for z in x:
                    if groups[z % R] < 2:
                        continue
                    value = exponent(x, g, z, p)
                    if exponent(x, g, z+R, p) != value or (p > 2 and exponent(x, g, z-R, p) != value):
                        return True
    return False


def fillings(h, v, left):
    """Only the successful trials matter. Also try extending a saturated repeat."""
    yield h+[1]*left, v
    if not left:
        return
    yield h, v+[1]*left
    if v:
        yield h, sorted(v)[:-1]+[max(v)+left]
    yield h+[left], v
    yield h, v+[left]


def excess(k, r, p, F, target):
    """Return None for no possible lost score, False for a possible obstruction."""
    possible = False
    for data in distances(k, r, p, F, target):
        i, j, _, t, *_ = data
        for h, v in shapes(k, r, p, target, *data):
            left = r-sum(h)-sum(v)
            if left < 0 or (left and i == 0 and j == k-1 and t):
                continue
            possible = True
            for a, d in fillings(h, v, left):
                if len(set(a))+len(set(d)) > 3:
                    continue
                f = Shape(k, tuple(a), tuple(d))
                assert f.r == r
                if f.score(i, j, p) < target:
                    continue
                # Check the actual exponent change at two positive widths.
                n = f.x[i]+p**(2*F+1)
                if any(f.at(n, p) != f.at(n+q*p**(target-1), p) for q in range(1, p)):
                    return True
    return False if possible else None


def survey():
    counts = Counter()
    gaps = []
    unresolved = []
    for k in range(6, 77):
        for r in range(6, k+1):
            for p in primes_through(4*k-1):
                F, P = Shape(k, (), (r,)).depth(p)
                if p != 2:
                    for target in range(2*F, F, -1):
                        result = excess(k, r, p, F, target)
                        if result is None:
                            continue
                        if result:
                            counts['high witnesses'] += 1
                        else:
                            unresolved.append((k, r, p, target))
                        break
                    else:
                        result = None
                    if result is not None:
                        continue
                if p <= k:
                    if base(k, r, p, P):
                        counts['base witnesses'] += 1
                    else:
                        gaps.append((k, r, p, P))
    assert gaps == [(46, r, 2, 2048) for r in range(6, 12)], gaps
    assert unresolved == [(76, r, 3, 12) for r in range(67, 77)], unresolved
    for _, r, _, _ in gaps:
        f = Shape(46, (), (1,)*r)
        assert f.x[0]-f.x[32] == 1024
        assert f.at(f.x[0], 2) != f.at(f.x[0]+512, 2)
    print(dict(counts))
    print('Six 2,048 bounds at height 46 resolved by the square argument.')
    print('Budgets requiring the score-12 exclusion proved in ThreeTypes.lean', [k*(k+1)//2+r for k, r, _, _ in unresolved])


def example(r, keep):
    """Return the retained or discarded example from the last ten budgets."""
    if not 67 <= r <= 76:
        raise ValueError('This example uses surplus 67 through 76')
    h, d = ((), r-51) if keep else ((1,)*(r-66), 15)
    return Shape(76, h, (d,)+(2,)*6+(1,)*39)


def examples():
    before = Shape(76, (), example(67, False).v)
    assert before.r == 66 and before.types == 3 and before.score(61, 75, 3) == 12
    for r in range(67, 77):
        for keep in (False, True):
            f = example(r, keep)
            raw = build(76, f.h, f.v)
            assert raw.offsets == f.x and sum(raw.parts) == 2926+r
            assert f.types == 4-keep and f.score(61, 75, 3) == 12-keep
            assert f.x[61] == 2187 and f.x[75:] == (243, 0)
            assert f.nearby(61) == (121+2*keep, 125)
            ns = [2187+3**t for t in (10, 11, 12)]
            vals = [order(raw.divisor(n), 3) for n in ns]
            assert vals == [f.at(n, 3) for n in ns]
            assert vals[0]+1 == vals[1] and vals[1]+1-keep == vals[2]
            if r == 67:
                print(f'{f.types} types, widths {ns}, divisor exponents {vals}')


if __name__ == '__main__':
    examples()
    survey()
