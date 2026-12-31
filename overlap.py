"""Can a single changing candidate beat its rivals at the same width?

Exact calculations for the lost factor of three at 26 and 27 twos.
See OVERLAP.md. Candidate numbers start at zero in coefficient order.
"""

from dataclasses import dataclass
from fractions import Fraction
from math import prod

from periods import _combine, _frontier, _representatives, contenders, local_tables


@dataclass(frozen=True)
class Comparison:
    width: int
    target: int
    nearest: int

    @property
    def ratio(self):
        return Fraction(self.nearest, self.target)


def geometry(f):
    """Return the vertical total and the actual aligned positions."""
    sizes = set(f.parts)
    k = len(sizes)
    v = sum(f.parts)-sum(sizes)
    aligned = {i for i, x in enumerate(f.offsets) if x+i*i == k*k+2*v}
    return v, aligned


def best_comparison(tables, target, rivals, cheap):
    """Maximise the smallest rival/target divisor ratio on a cheap lift.

    The other cheap lift has the identical vector of 3-parts. At each
    prime remove dominated choices and scale all ratios to one denominator.
    For unchosen primes use each rival's own maximum as an upper bound.
    """
    if not rivals or target in rivals:
        raise ValueError("Choose at least one rival distinct from the target")
    ids = (target, *rivals)
    fixed = []
    options = []
    denominator = 1
    for p, rows in tables.items():
        vectors = [tuple(row[j] for j in ids) for row in rows]
        frontier = ([(vectors[cheap], cheap)] if p == 3 else
                    _frontier(_representatives(vectors), 0))
        scale = max(v[0] for v, _ in frontier)
        denominator *= scale
        choices = [(tuple(x*(scale//v[0]) for x in v[1:]), r) for v, r in frontier]
        if len(choices) == 1:
            fixed.append((len(rows), *choices[0]))
        else:
            options.append((len(rows), choices))

    # The 3-part is fixed, so there is always at least one fixed block.
    start = tuple(map(prod, zip(*(v for _, v, _ in fixed))))
    bounds = [(1,)*len(rivals)]
    for _, choices in reversed(options):
        upper = map(max, zip(*(v for v, _ in choices)))
        bounds.append(tuple(x*y for x, y in zip(bounds[-1], upper)))
    bounds.reverse()
    best = 0
    winner = []

    def search(i, values, path):
        nonlocal best, winner
        if any(x*y <= best for x, y in zip(values, bounds[i])):
            return
        if i == len(options):
            best = min(values)
            winner = path
            return
        modulus, choices = options[i]
        for v, r in choices:
            search(i+1, tuple(x*y for x, y in zip(values, v)), path+[(modulus, r)])

    search(0, start, [])
    width = _combine(winner+[(m, r) for m, _, r in fixed])
    return width, Fraction(best, denominator)


class Case:
    def __init__(self, b):
        if b not in (26, 27):
            raise ValueError("The single changing candidates here are for 26 and 27")
        self.budget = b
        self.fs = contenders(b)
        self.tables = local_tables(b, self.fs)
        self.groups, self.indices = zip(*(geometry(f) for f in self.fs))
        self.target, self.start = (19, 44) if b == 26 else (41, 46)
        self.cheap = self.start+81
        self.all = tuple(range(len(self.fs)))
        self.rivals = (0, 1, 9, 16, 24) if b == 26 else (0, 1, 8, 20)

    def covering(self, lo, hi):
        """All candidates aligned at every index from lo through hi."""
        run = set(range(lo, hi+1))
        return tuple(i for i in self.all if run <= self.indices[i])

    def centres(self, first, last):
        return tuple(i for i in self.all if first <= self.groups[i] <= last)

    def compare(self, ids):
        if self.target not in ids:
            raise ValueError("This collection omits the changing candidate")
        rivals = tuple(j for j in ids if j != self.target)
        n, ratio = best_comparison(self.tables, self.target, rivals, self.cheap)
        d = self.fs[self.target].divisor(n)
        result = Comparison(n, d, min(self.fs[i].divisor(n) for i in rivals))
        if result.ratio != ratio:
            raise ArithmeticError("The witness disagrees with the search")
        return result


if __name__ == "__main__":
    for b in (26, 27):
        case = Case(b)
        print(f"Budget {b}, candidate {case.target}")
        for name, ids in [
                ("All candidates", case.all),
                ("Small blocking set", (case.target, *case.rivals)),
                *((f"Aligned at {i} through {j}", case.covering(i, j))
                  for i in range(1, 6) for j in range(i, 6))]:
            result = case.compare(ids)
            print(f"  {name:24} {len(ids):2} candidates   best ratio "
                  f"{str(result.ratio):>10}   width {result.width}")
