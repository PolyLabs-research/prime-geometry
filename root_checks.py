"""Check the root and reconstruction identities in ROOTS.md at height 400."""
from math import isqrt, prod

from quasi import evaluate
from sparse import Shape
from square_core import build


def recover_gaps(x, budget):
    """Recover all size gaps from the offsets and budget alone."""
    g = []
    for i in range(1, len(x)-1):
        q, r = divmod(x[i]-x[i+1], 2*i+1)
        g.append(1 if r else q)
    return tuple([2*budget-x[0]-sum(g)]+g)


def root_checks(f):
    raw = build(f.k, f.h, f.v)
    x = f.x
    g, c = f.steps
    assert x == raw.offsets
    assert recover_gaps(x, sum(raw.parts)) == g == raw.gaps
    A = isqrt(16*f.k-1)+1
    assert f.k >= 2*A+1+isqrt(128*f.k)
    total = 0
    for j in range(1, f.k):
        value = evaluate(raw.numerator, x[j])
        derivative = prod(x[j]-z for z in x if z != x[j])
        assert value*c[j-1]*c[j] == (c[j-1]-c[j])*derivative
        if j >= A and f.k-j not in f.v:
            assert value*evaluate(raw.numerator, x[j]-1) < 0
            total += 1
    return total


if __name__ == '__main__':
    tests = [
        Shape(400, (), ()), Shape(400, (), (400,)), Shape(400, (400,), ()),
        Shape(400, (1,)*400, ()), Shape(400, (), (1,)*400),
        Shape(400, (1,)*22, tuple(range(1, 28))),
        Shape(400, tuple(range(1, 20))+(20,), tuple(range(1, 20))),
        Shape(400, (1,)*80, (320,)), Shape(400, (80,), (1,)*320),
    ]
    print(len(tests), 'lists,', sum(root_checks(f) for f in tests), 'unit root intervals')
