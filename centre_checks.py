"""Check the common-offset comparison and examples from CENTRES.md."""
from collections import Counter, defaultdict
from math import lcm, prod

from displaced_checks import centres
from periods import contenders, triangular
from square_core import build
from square_core_checks import costs


def compare_group(k, H, V, group):
    """At the common offset compare all actual gcds, including endpoint cases."""
    j = H
    a = k*k+2*V-j*j
    unit = build(k, (1,)*H, (1,)*V)
    best = unit.divisor(a)
    ties = 0
    assert unit in group
    for f in group:
        _, h, v = costs(f)
        assert f.offsets[j] == a
        left = 2*j-1 if j else 1
        right = 2*j+1+2*v.count(k-j) if j < k else 1
        value = f.divisor(a)
        assert value*lcm(left, right) == prod(abs(a-x) for x in f.offsets if x != a)
        if f == unit:
            continue
        assert all(x >= y for x, y in zip(f.offsets[:j], unit.offsets[:j]))
        assert all(x <= y for x, y in zip(f.offsets[j+1:], unit.offsets[j+1:]))
        if H+V == k and V == 2 and h == [1]*H and v == [2]:
            assert value == best and f.numerator[::-1] > unit.numerator[::-1]
            ties += 1
        else:
            assert value > best
    assert ties == int(H+V == k and V == 2)
    return ties


def check_groups():
    groups = pairs = ties = 0
    for k in range(1, 19):
        for r in range(k+1):
            by_total = defaultdict(list)
            for f in contenders(triangular(k)+r):
                _, h, v = costs(f)
                by_total[sum(h), sum(v)].append(f)
            assert len(by_total) == r+1
            for (H, V), group in by_total.items():
                groups += 1
                pairs += len(group)-1
                ties += compare_group(k, H, V, group)
    assert (groups, pairs, ties) == (1329, 111879, 17)
    print(f'{groups:,} groups, {pairs-ties:,} strict comparisons and {ties} ties.')


def prices(k, h, v, m):
    f = build(k, h, v)
    shifts = [sum(i+d >= k for d in v) for i in range(k)]
    w = [sum(sorted(v, reverse=True)[j:]) for j in range(m+1)]
    assert w == [sum(max(t-j, 0) for t in shifts) for j in range(m+1)]
    price = sum(max(m-t, 0)**2 for t in shifts)
    assert price == k*m*m-(2*m-1)*w[0]+2*sum(w[1:m])+w[m]
    return Counter(centres(f)[:-1]), price


def examples():
    listed, target = prices(60, [], [30, 20, 10], 3)
    rival, other = prices(60, [], [20, 20, 20], 3)
    assert listed == {3720: 30, 3781: 10, 3864: 10, 3969: 10}
    assert rival == {3720: 40, 3969: 20}
    assert (target, other) == (320, 360)
    for k in range(4, 19):
        for a in range(1, k):
            f = build(k, [a], [k-a])
            assert centres(f)[:-1] == (k*k+2*k-1,)*a + ((k+1)**2,)*(k-a)
    print('Price example and two-centre family checked.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    examples()
    check_groups()
