"""Local certificates for the combined period. See SPARSE.md.

Positions and steps are zero-based. A marked position preserves the
offset and incident odd multipliers. A marked step preserves both
offsets and its size gap. The construction uses no prime factorization.
"""
from bisect import bisect_left
from collections import defaultdict
from dataclasses import dataclass, field
from functools import cached_property


def order(x, p):
    if not x:
        raise ValueError('Expected a nonzero difference')
    count = 0
    while x % p == 0:
        x //= p
        count += 1
    return count


def regroup(items, cuts):
    """Preserve sums throughout, also multiplicities above the first cut."""
    groups = defaultdict(list)
    limits = sorted(cuts)
    for a in items:
        groups[bisect_left(limits, a)].append(a)
    result = []
    for group, part in groups.items():
        if group == 0:
            result.extend([1]*sum(part))
        else:
            q, r = divmod(sum(part), len(part))
            result.extend([q]*(len(part)-r)+[q+1]*r)
    return tuple(sorted(result))


@dataclass(frozen=True)
class Shape:
    k: int
    h: tuple
    v: tuple

    def __post_init__(self):
        if self.k < 1 or self.r > self.k or any(z <= 0 for z in self.h+self.v):
            raise ValueError('Expected positive costs of sum at most the height')

    @property
    def r(self):
        return sum(self.h)+sum(self.v)

    @property
    def types(self):
        return len(set(self.h))+len(set(self.v))

    @property
    def bound(self):
        return self.k**2+2*self.r

    @cached_property
    def steps(self):
        g = [1]*self.k
        c = [0]*self.k
        for a in self.h:
            g[a-1] += 1
        for d in self.v:
            c[self.k-d] += 1
        active = 0
        for j in range(self.k):
            active += c[j]
            c[j] = 2*(j+active)+1
        return tuple(g), tuple(c)

    @cached_property
    def x(self):
        g, c = self.steps
        x = [0]*(self.k+1)
        for j in reversed(range(self.k)):
            x[j] = x[j+1]+g[j]*c[j]
        return tuple(x)

    def nearby(self, i):
        return self.steps[1][max(0, i-1):i+1]

    def penalty(self, i, p):
        return max(order(y, p) for y in self.nearby(i))

    def score(self, i, j, p):
        x = self.x
        return (order(x[i]-x[j], p)+order(x[i]-x[j+1], p)
                -order(self.steps[0][j], p)-self.penalty(i, p))

    def depth(self, p):
        F, P = 0, 1
        while P*p <= self.bound:
            F, P = F+1, P*p
        return F, P

    def at(self, width, p):
        """Exact valuation, including at an offset."""
        if width in self.x:
            i = self.x.index(width)
            return sum(order(width-z, p) for z in self.x if z != width)-self.penalty(i, p)
        w = [order(width-z, p) for z in self.x]
        return sum(w)-max([w[0]]+[a+b-order(g, p) for a, b, g in zip(w, w[1:], self.steps[0])])


@dataclass
class Marks:
    source: Shape
    points: set = field(default_factory=set)
    edges: set = field(default_factory=set)
    freeze: bool = False

    def guard(self, number):
        """Keep a hit or the gap containing the specified number."""
        x = self.source.x
        if number > self.source.bound or number < 0:
            return
        if number in x:
            self.points.add(x.index(number))
        elif number > x[0]:
            self.points.add(0)
        else:
            self.edges.add(next(j for j in range(len(x)-1) if x[j] > number > x[j+1]))

    def compress(self):
        f = self.source
        hc, vc = set(), set()
        H, V = sum(f.h), sum(f.v)
        for i in self.points:
            assert 0 <= i <= f.k
            if i < H:
                hc.add(i)
            elif i == f.k:
                vc.add(0)
            elif f.k-i <= V:
                vc.update((f.k-i-1, f.k-i))
        for j in self.edges:
            assert 0 <= j < f.k
            if j < H:
                hc.update((j, j+1))
            elif f.k-j <= V:
                vc.add(f.k-j-1)
        v = sorted(f.v)
        fixed = (v.pop(),) if v and self.freeze else ()
        result = Shape(f.k, regroup(f.h, hc), regroup(v, vc)+fixed)
        assert sum(result.h) == H and sum(result.v) == V
        assert result.types <= 2+3*(len(self.points)+len(self.edges))+len(fixed)
        for i in self.points:
            assert (f.x[i], f.nearby(i)) == (result.x[i], result.nearby(i))
        for j in self.edges:
            assert f.x[j:j+2] == result.x[j:j+2] and f.steps[0][j] == result.steps[0][j]
        return result


def high_marks(f, i, j, p):
    """Protect a score above F. Return None for a possibly cancelled one-step gain."""
    F, P = f.depth(p)
    score = f.score(i, j, p)
    if score <= F:
        raise ValueError('The score must exceed the distance bound exponent')
    marks = Marks(f, {i}, {j})
    if score >= F+2:
        return marks
    # A missing child residue has at most one possible integer in [0,K].
    start = f.x[i] % P
    positions = {y: z for z, y in enumerate(f.x)}
    for a in range(p):
        number = start+a*P
        if number not in positions:
            marks.guard(number)
            return marks
    # Two different savings at occupied siblings force a change.
    for a in range(p):
        l = positions[start+a*P]
        if f.penalty(l, p) != f.penalty(i, p):
            marks.points.add(l)
            return marks
    return None


def band_marks(f, i, other, p):
    """Protect a difference at depth F between two siblings in the narrow end bands.

    Use an actual index i and the residue 'other' modulo P. The compared
    width is an offset in the other residue if occupied, else the residue itself.
    """
    F, P = f.depth(p)
    k, r, m = f.k, f.r, f.r//2
    start = f.x[i] % P
    R = P//p
    if not (F >= 1 and 0 <= other < P and start != other and start % R == other % R):
        raise ValueError('Expected distinct sibling residues')
    if not (2*r < k and max(r*r+2*r, 2*k*m-m*m+2*r, 2*k-1+2*r) < P):
        raise ValueError('The end bands or a step may be too wide')
    marks = Marks(f, freeze=True)

    def protect(residue):
        for lo, hi in ((k*k-r*r, f.bound), (0, 2*k*m-m*m+2*r)):
            number = lo+(residue-lo) % P
            if number <= hi:
                marks.guard(number)

    x = f.x
    protect(other)
    alt = next((y for y in x if y % P == other), None)
    if alt is not None:
        protect(start)
        assert f.at(x[i], p) != f.at(alt, p)
    else:
        assert f.at(x[i], p) > f.at(other, p)
        marks.points.add(i)
        pair = next((l for l, y in enumerate(x) if l != i and y % P == start), None)
        if pair is not None:
            marks.points.add(pair)
        else:
            # Preserve one omission achieving the maximum at the empty sibling.
            w = [order(other-y, p) for y in x]
            savings = [a+b-order(g, p) for a, b, g in zip(w, w[1:], f.steps[0])]
            if w[0] > max(savings):
                marks.points.add(0)
            else:
                marks.edges.add(savings.index(max(savings)))
    assert len(marks.points)+len(marks.edges) <= 4
    return marks
