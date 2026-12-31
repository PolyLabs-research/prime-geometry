"""The shortest eventual formula period of a fixed-budget disjoint-pair walk.

Uses the budget only. The tables are local to one prime at a time.
See PERIODS.md for the staircase formula and LOSSES.md for the next budget.
"""

from dataclasses import dataclass
from itertools import product
from math import lcm, prod
from random import Random

from divisor_periods import components, joint_period, primes_through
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


def staircase_fast(k):
    """Same answer via the balanced sums of powers criterion."""
    if k < 0:
        raise ValueError("Negative staircase height")
    result = 1
    for p in primes_through(max(k, 2*k-3)):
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


def local_tables(b, families):
    """For each prime store the vector of local divisor parts by residue."""
    tables = {}
    for p, blocks in components(b, families, materialize=True):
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


def _improve(options, i, initial, attempts):
    """Try to make i win by improving its worst rival ratios first.

    This only supplies positive witnesses. A miss always leaves the
    exhaustive search to decide whether the shift can be removed.
    """
    rng = Random(100+i)
    groups = list(options)
    for trial in range(attempts):
        if trial:
            rng.shuffle(groups)
        values = initial
        chosen = {}
        for m, options_m in groups:
            factors, r = options_m[0]
            if trial:
                lowest = min(v[i] for v, _ in options_m)
                factors, r = rng.choice([pair for pair in options_m if pair[0][i] == lowest])
            values = _multiply(values, factors)
            chosen[m] = factors, r

        def wins():
            return min(range(len(values)), key=values.__getitem__) == i

        if wins():
            return [(m, r) for m, (_, r) in chosen.items()]
        for _ in range(6):
            changed = False
            for m, options_m in groups:
                old, old_r = chosen[m]
                base = tuple(x//y for x, y in zip(values, old))
                common = max(v[i] for v, _ in options_m)

                def quality(pair):
                    v, _ = pair
                    scale = common//v[i]
                    return sorted(x*y*scale for x, y in zip(base, v))

                best = max(options_m, key=quality)
                if best[1] != old_r and quality(best) > quality(chosen[m]):
                    chosen[m] = best
                    values = _multiply(base, best[0])
                    changed = True
                    if wins():
                        return [(m, r) for m, (_, r) in chosen.items()]
            if not changed:
                break
    return None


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
    ordered = sorted(trials.items())
    if len(ranks) >= 30:
        # Distinct primes can have the same table length only when
        # both are constant. Fold these into the starting costs.
        varying = [(m, opts) for m, opts in options if m > 1]
        for attempts in (2, 16):
            for (_, i, v), (r, s) in ordered[:12]:
                for m, opts in options:
                    if m == 1:
                        v = _multiply(v, opts[0][0])
                path = _improve(varying, i, v, attempts)
                if path is not None:
                    return _combine(path+[(len(rows), r)]), _combine(path+[(len(rows), s)])
    for (_, i, v), (r, s) in ordered:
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
        # Often even residue zero certifies that the full power is needed.
        if size > 1:
            shift = joint//p
            for n in (0, 1, b, 2*b, 2*b-1, families[0].offsets[0]):
                if branch(families, n) != branch(families, n+shift):
                    changes[p] = (n, n+shift)
                    break
            if p in changes:
                continue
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


def extra_candidates(k):
    """The only top-degree partitions one above the kth triangular budget."""
    if k < 1:
        raise ValueError("Expected a positive staircase height")
    return (Family.build((k+1, *range(k-1, 0, -1))),
            Family.build((*range(k, 0, -1), 1)))


def shortest_period(b):
    k = exponent(b)
    if b == triangular(k):
        return staircase_fast(k)
    if b == triangular(k) + 1:
        # At one more than a triangular budget both candidates retain
        # their entire periods when we take the winning formula.
        return joint_period(b, extra_candidates(k))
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
