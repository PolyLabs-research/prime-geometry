"""The shortest eventual formula period of a fixed-budget disjoint-pair walk.

Uses the budget only. The tables are local to one prime at a time.
See PERIODS.md for the proof, including the special staircase formula.
"""

from dataclasses import dataclass
from itertools import product
from math import gcd, isqrt, lcm, prod

from growth import exponent
from quasi import Family


def triangular(k):
    return k*(k+1)//2


def staircase_period(k):
    """Closed form for a budget of 1 + ... + k. Empty lcm is one."""
    if k < 0:
        raise ValueError("Negative staircase height")
    result = 1
    for i in range(2, k+1):
        for j in range(i-1):
            result = lcm(result, i*i - j*j)
    return result


def _small_primes(bound):
    """Only primes up to twice the budget can enter a period."""
    for p in range(2, bound+1):
        if all(p % j for j in range(2, isqrt(p)+1)):
            yield p


def staircase_fast(k):
    """Same answer via the balanced sums of powers criterion."""
    if k < 0:
        raise ValueError("Negative staircase height")
    result = 1
    for p in _small_primes(max(k, 2*k-3)):
        power = 1
        while power*p <= k:
            power *= p
        result *= power*power
        if p <= 2*k-3 and (p+1)*power <= 2*k:
            result *= p
    return result


def _partitions(b, k, bound):
    """Only partitions with exactly k distinct sizes can be relevant."""
    if k == 0:
        if b == 0:
            yield ()
        return
    room = b-triangular(k-1)
    for size in range(k, min(room, bound)+1):
        for count in range(1, room//size+1):
            for tail in _partitions(b-count*size, k-1, size-1):
                yield (size,)*count + tail


def contenders(b):
    """Sort by the eventual order of the monic raw polynomials."""
    candidates = (Family.build(p) for p in _partitions(b, exponent(b), b))
    return sorted(candidates, key=lambda f: f.numerator[::-1], reverse=True)


def _power_in(d, p):
    result = 1
    while d % p == 0:
        result *= p
        d //= p
    return result


def _component(f, p, cap, largest):
    """Least local period of one divisor, using the bounds in QUASI.md."""
    height = _power_in(largest, p)
    if height == 1:
        return (1,)
    values = tuple(gcd(f.divisor(n), height) for n in range(min(cap, height)))
    while len(values) > 1:
        step = len(values)//p
        if values[step:] != values[:-step]:
            break
        values = values[:step]
    return values


def local_tables(b, families):
    """For each prime store the vector of local divisor parts by residue."""
    maxima = [f.modulus() for f in families]
    tables = {}
    for p in _small_primes(2*b):
        power = p
        while power*p <= 2*b:
            power *= p
        blocks = [_component(f, p, power*power, m) for f, m in zip(families, maxima)]
        size = max(map(len, blocks))
        if size > 1 or any(w[0] != 1 for w in blocks):
            tables[p] = tuple(tuple(w[r % len(w)] for w in blocks) for r in range(size))
    return tables


def _multiply(a, b):
    return tuple(x*y for x, y in zip(a, b))


def _key(values, ranks):
    return min(zip(values, ranks))


def branch(families, n):
    """Identify a polynomial by its common divisor and monic numerator."""
    best = min(range(len(families)), key=lambda i: families[i].divisor(n))
    f = families[best]
    return f.divisor(n), f.numerator


def _representatives(rows):
    """Keep one residue per vector of local factors."""
    result = {}
    for r, values in enumerate(rows):
        result.setdefault(values, r)
    return list(result.items())


def _frontier(options, i):
    """Remove choices weakly worse against every rival of i."""
    def better(x, y):
        return all(a*y[i] >= b*x[i] for a, b in zip(x, y))

    keep = []
    for values, r in options:
        if any(better(x, values) for x, _ in keep):
            continue
        keep = [(x, s) for x, s in keep if not better(values, x)]
        keep.append((values, r))
    return keep


def _winning_completion(options, i, initial):
    """Search for other coordinates where i wins. Numerators are distinct."""
    groups = [(m, _frontier(rows, i)) for m, rows in options]
    groups.sort(key=lambda pair: len(pair[1]))
    # Upper bounds on every rival/target ratio still available from depth t.
    # All local entries are powers of the same prime, so the scaling is exact.
    bounds = [((1,)*len(initial), 1)]
    for _, rows in reversed(groups):
        common = max(v[i] for v, _ in rows)
        best = tuple(max(v[j]*(common//v[i]) for v, _ in rows) for j in range(len(initial)))
        nums, den = bounds[-1]
        bounds.append((_multiply(best, nums), common*den))
    bounds.reverse()

    def search(t, values):
        best, den = bounds[t]
        target = values[i]*den
        if any(x*best[j] < target + (j < i) for j, x in enumerate(values)):
            return None
        if t == len(groups):
            return []
        m, rows = groups[t]
        for factors, r in rows:
            path = search(t+1, _multiply(factors, values))
            if path is not None:
                return path + [(m, r)]
        return None

    return search(0, initial)


def _combine(residues):
    """Combine one choice of width for each coprime local table."""
    n, step = 0, 1
    for m, r in residues:
        n += step * (((r-n)*pow(step, -1, m)) % m)
        step *= m
    return n


def _obstruction(tables, p, step, ranks):
    """Two widths equal on every other coordinate but with different outputs.

    Test a proposed smaller p-period. Each residue is compared with the
    first representative of its class. With distinct numerators it suffices
    to find a family winning on the side where its divisor is lower.
    """
    rows = tables[p]
    options = [(len(v), _representatives(v)) for q, v in tables.items() if p != q]
    pairs = {}
    for r, a in enumerate(rows):
        s = r % step
        b = rows[s]
        if a != b:
            pairs.setdefault((a, b), (r, s))
    if len(set(ranks)) != len(ranks):
        # Tied families may supply the identical polynomial after a change.
        # In that case compare the polynomial labels directly.
        for (a, b), (r, s) in pairs.items():
            for parts in product(*(choices for _, choices in options)):
                x, y = a, b
                for values, _ in parts:
                    x, y = _multiply(x, values), _multiply(y, values)
                if _key(x, ranks) != _key(y, ranks):
                    path = [(m, t) for (m, _), (_, t) in zip(options, parts)]
                    return _combine(path+[(len(rows), r)]), _combine(path+[(len(rows), s)])
        return None

    # One successful change proves that this digit cannot be dropped.
    trials = {}
    for (a, b), (r, s) in pairs.items():
        for i, (x, y) in enumerate(zip(a, b)):
            if x < y:
                trials.setdefault((x, i, a), (r, s))
            elif y < x:
                trials.setdefault((y, i, b), (s, r))
    for (_, i, v), (r, s) in sorted(trials.items()):
        path = _winning_completion(options, i, v)
        if path is not None:
            return _combine(path+[(len(rows), r)]), _combine(path+[(len(rows), s)])
    return None


@dataclass
class Prediction:
    budget: int
    joint: int
    period: int
    witnesses: dict


def predict(b):
    """Return the exact shortest eventual formula period with minimality tests."""
    if b < 0:
        raise ValueError("Negative budget")
    if not b:
        return Prediction(0, 1, 1, {})
    families = contenders(b)
    # Equal numerators get the same rank. A smaller rank wins at equal divisor.
    order = {}
    ranks = [order.setdefault(f.numerator, i) for i, f in enumerate(families)]
    tables = local_tables(b, families)
    joint = prod(map(len, tables.values()))
    period = joint
    changes = {}
    for p, rows in tables.items():
        size = len(rows)
        while size > 1:
            hit = _obstruction(tables, p, size//p, ranks)
            if hit is not None:
                changes[p] = hit
                break
            size //= p
            period //= p

    # A single width witnessing failure of each shift period/p suffices.
    witnesses = {}
    for p, (a, b2) in changes.items():
        shift = period//p
        if (a-b2) % shift or branch(families, a) == branch(families, b2):
            raise ArithmeticError("Inconsistent local witness")
        for j in range(p):
            n = (a+j*shift) % period
            if branch(families, n) != branch(families, n+shift):
                witnesses[p] = n
                break
        else:
            raise ArithmeticError("Missing shift witness")
    return Prediction(b, joint, period, witnesses)


def shortest_period(b):
    k = exponent(b)
    if b == triangular(k):
        return staircase_fast(k)
    return predict(b).period


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('budgets', nargs='+', type=int)
    parser.add_argument('--check', action='store_true', help='also show the joint bound and failed shifts')
    args = parser.parse_args()
    for b in args.budgets:
        if b < 0:
            parser.error("Budgets must be nonnegative")
        if args.check:
            info = predict(b)
            print(f"{b} twos   joint period {info.joint:,}   shortest formula period {info.period:,}")
            for p, r in info.witnesses.items():
                print(f"  Shift by {info.period//p:,} fails at residue {r:,}")
        else:
            print(f"{b} twos   shortest formula period {shortest_period(b):,}")
