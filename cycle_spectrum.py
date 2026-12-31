"""Predict periods for three, four or five twos and check against the original turns.

Run with Python 3.10+. Counts are multiplicities of cycles, not of words.
The prediction functions do not enumerate the legal words.
"""

from collections import Counter
from itertools import combinations, combinations_with_replacement
from math import comb, gcd

from check import turn


def visit(x, n, b):
    """Read position one from the low bit. Append the updated bit at the far end."""
    raise_first = (x & 1) == 0 and x.bit_count() < b
    return (x >> 1) | (int(raise_first) << (n - 1))


def singletons(n, b):
    """Visit periods through interior singletons, ROTATIONS.md family 1."""
    if b < 3 or n < b + 1:
        raise ValueError("Need 3 <= b < n")
    h = gcd(n - 3, b - 2)
    size = (n - 3) * (n + b - 1) + 2 * (b - 2)
    return Counter({size // h: h})


def separated(n, b):
    """Visit periods through b-2 separated interior marks, ROTATIONS.md family 2."""
    r = b - 2
    places = n - r - 1
    if r < 1 or places < r:
        raise ValueError("Need b >= 3 and n >= 2b-3")
    # A repeated subset of least period p consists of places/p copies.
    # Count words fixed by this repetition, then remove smaller periods.
    primitive = {}
    lengths = Counter()
    for copies in range(gcd(places, r), 0, -1):
        if places % copies or r % copies:
            continue
        p, wraps = places // copies, r // copies
        words = comb(p, wraps) - sum(v for d, v in primitive.items() if p % d == 0)
        primitive[p] = words
        assert words >= 0 and words % p == 0
        lengths[p * (n + 2) - n * wraps] += words // p
    return +lengths


def multisets(n, r, a):
    """Count visit cycles meeting the section of MULTISETS.md, by period.

    There are r high choices, a free twos and total budget b = a + r.
    The least period of the multiset divides the order of the rotation.
    """
    if r < 1 or a < 2 or n < a + 2 * r:
        raise ValueError("Need r >= 1, a >= 2 and n >= a + 2r")
    q, s = n - 2 * r - 1, a - 1
    order = q // gcd(q, s)
    primitive = {}
    lengths = Counter()
    for p in range(1, order + 1):
        if order % p:
            continue
        d = gcd(q, p * s)
        copies = q // d
        fixed = comb(r // copies + d - 1, d - 1) if r % copies == 0 else 0
        words = fixed - sum(v for k, v in primitive.items() if p % k == 0)
        primitive[p] = words
        assert words >= 0 and words % p == 0
        if words:
            wraps, rest = divmod(p * r * s, q)
            assert rest == 0
            lengths[p * (n + a) + 2 * wraps] += words // p
    return lengths


def isolated(q, weight):
    """Isolated ones in q numbered circular positions, by least visit period."""
    if q < 2 * weight:
        return Counter()
    primitive = {}
    lengths = Counter()
    for copies in range(weight, 0, -1):
        if q % copies or weight % copies:
            continue
        p, ones = q // copies, weight // copies
        all_words = p * comb(p - ones - 1, ones - 1) // ones
        words = all_words - sum(v for d, v in primitive.items() if p % d == 0)
        primitive[p] = words
        assert words >= 0 and words % p == 0
        lengths[p] += words // p
    return +lengths


def five_families(n):
    """The five-twos partition, indexed by the shape at minimum weight."""
    if n == 5:
        return {"complement": Counter({10: 3, 2: 1})}
    if n == 6:
        return {"six pairs": Counter({12: 4, 11: 1, 4: 1})}
    q = n - 5
    two = n * n - 2 * n - 7
    if q % 2:
        apart = Counter({two: (q + 1) // 2})
    elif q % 4:
        apart = Counter({two // 2: q + 1})
    else:
        apart = Counter({two // 2: q, two // 4: 2})
    three = n * n - 3 * n - 8
    mixed = Counter({three: (n - 7) // 2})
    if n % 2 == 0:
        mixed[three // 2] += 1
    return {
        "isolated": isolated(n + 1, 5),
        "one run": Counter({n + 5: 1}),
        "singleton": singletons(n, 5),
        "two adjacent": Counter({n * n - 3 * n - 14: 1}),
        "two separated": apart,
        "pair and single": +mixed,
        "separated": separated(n, 5),
    }


def visit_families(n, b):
    """Complete classification for b=3,4,5. Each entry counts visit cycles."""
    if b not in (3, 4, 5) or n < b:
        raise ValueError("Need n >= b with b = 3, 4 or 5")
    if b == 5:
        return five_families(n)
    if n == b == 4:
        return {"complement": Counter({8: 2})}
    families = {
        "isolated": isolated(n + 1, b),
        "one run": Counter({n + b: 1}),
    }
    if b == 3:
        families["singleton"] = Counter({n * (n - 1) - 4: 1})
    else:
        # For two runs 11 the shorter distance fixes the rotation class.
        q = n + 2
        families["two runs"] = Counter(q if 2 * d < q else q // 2
                                       for d in range(4, q // 2 + 1))
        families["singleton"] = singletons(n, 4)
        families["separated"] = separated(n, 4)
    return families


def as_turns(n, lengths):
    """A full turn jumps n places around each visit cycle."""
    result = Counter()
    for size, count in lengths.items():
        g = gcd(n, size)
        result[size // g] += g * count
    return result


def spectrum(n, b):
    """Return a Counter mapping least full-turn period to number of cycles."""
    lengths = sum(visit_families(n, b).values(), Counter())
    return as_turns(n, lengths)


def legal(n, b):
    # Generate directly, even when all 2**n bit strings would be impractical.
    for weight in range(b + 1):
        for idx in combinations(range(n), weight):
            yield sum(1 << j for j in idx)


def orbits(starts, advance):
    unseen = set(starts)
    while unseen:
        start = unseen.pop()
        cycle = [start]
        x = advance(start)
        while x != start:
            unseen.remove(x)
            cycle.append(x)
            x = advance(x)
        yield cycle


def family(cycle, n, b):
    if n == b and b in (4, 5):
        return "complement"
    if (n, b) == (6, 5):
        return "six pairs"
    lowest = min(cycle, key=int.bit_count)
    weight = lowest.bit_count()
    if weight == 0:
        return "one run"
    if weight == 1:
        return "singleton"
    if weight == b - 1:
        return "isolated"
    if b == 5:
        adjacent = bool(lowest & (lowest >> 1))
        assert all(bool(x & (x >> 1)) == adjacent for x in cycle if x.bit_count() == weight)
        if weight == 2:
            return "two adjacent" if adjacent else "two separated"
        assert weight == 3
        return "pair and single" if adjacent else "separated"
    assert b == 4 and weight == 2
    return "two runs" if lowest & (lowest >> 1) else "separated"


def check_grid(n, b):
    starts = set(legal(n, b))
    assert len(starts) == sum(comb(n, j) for j in range(b + 1))
    forecast = visit_families(n, b)
    observed = {key: Counter() for key in forecast}
    for path in orbits(starts, lambda x: visit(x, n, b)):
        observed[family(path, n, b)][len(path)] += 1
        # This checks the queue convention at every word, including wraparound.
        for i, x in enumerate(path):
            assert turn(x, n, b) == path[(i + n) % len(path)]
    assert forecast == observed, (n, b, forecast, observed)
    direct = Counter(map(len, orbits(starts, lambda x: turn(x, n, b))))
    assert spectrum(n, b) == direct, (n, b, direct)
    return len(starts)


def check_larger_budgets(limit):
    """Check return positions and times for both sections without tracing other cycles."""
    grid_count, legs = 0, 0
    for n in range(4, limit + 1):
        for b in range(3, n):
            grid_count += 1
            for j in range(3, n):
                y, s, size = j - 3, b - 2, n - 3
                expected = 1 << ((y - s) % size + 2)
                t = n + b - 1 + 2 * (y < s)
                x = 1 << (j - 1)
                for i in range(1, t + 1):
                    x = visit(x, n, b)
                    assert (x.bit_count() == 1 and 4 <= x < 1 << (n - 1)) == (i == t)
                assert x == expected
                legs += 1
            if n < 2 * b - 3:
                continue
            r, size = b - 2, n - b + 1
            lengths = Counter()

            def section(labels):
                return sum(1 << (v + i + 1) for i, v in enumerate(labels))

            def rotate(labels):
                return tuple(sorted((v - 1) % size for v in labels))

            for path in orbits(combinations(range(size), r), rotate):
                elapsed = 0
                for labels in path:
                    x = section(labels)
                    t = 2 if labels[0] == 0 else n + 2
                    for i in range(1, t + 1):
                        x = visit(x, n, b)
                        assert (x.bit_count() == r) == (i == t)
                    assert x == section(rotate(labels))
                    elapsed += t
                    legs += 1
                lengths[elapsed] += 1
            assert lengths == separated(n, b)
            if b == 3:
                assert lengths == singletons(n, b)
    return grid_count, legs


def multiset_word(labels):
    """Place the first high at position y_1 + 3, the next at y_2 + 5, etc."""
    return sum(1 << (y + 2 * t) for t, y in enumerate(labels, start=1))


def check_section(n, r, a):
    """Simulate every leg, checking the endpoint, minimality and cycle counts."""
    q, s = n - 2 * r - 1, a - 1

    def rotate(labels):
        return tuple(sorted((y - s) % q for y in labels))

    lengths = Counter()
    forbidden = 3 | (1 << (n - 1))  # Positions 1, 2 and n.
    sections = combinations_with_replacement(range(q), r)
    for path in orbits(sections, rotate):
        elapsed = 0
        for labels in path:
            x = multiset_word(labels)
            cost = n + a + 2 * sum(y < s for y in labels)
            for t in range(1, cost + 1):
                x = visit(x, n, r + a)
                assert x.bit_count() >= r
                inside = x.bit_count() == r and not (x & forbidden or x & (x >> 1))
                assert inside == (t == cost), (n, r, a, labels, t)
            assert x == multiset_word(rotate(labels))
            elapsed += cost
        lengths[elapsed] += 1

    assert lengths == multisets(n, r, a), (n, r, a, lengths)
    count = comb(q + r - 1, r)
    starts = (n + a) * count + 2 * s * comb(q + r - 1, r - 1)
    assert sum(lengths.elements()) == starts
    if r == 1:
        assert lengths == singletons(n, a + 1)
    if a == 2:
        assert lengths == separated(n, r + 2)
    if (r, a) == (2, 3):
        assert lengths == five_families(n)["two separated"]
    return count


def check_multisets(limit):
    triples = legs = 0
    for n in range(4, limit + 1):
        for r in range(1, (n - 2) // 2 + 1):
            for a in range(2, n - 2 * r + 1):
                legs += check_section(n, r, a)
                triples += 1
    return triples, legs


def check_examples():
    low = [11, 17, 29, 41, 59, 71, 101, 107]
    for n, total, period in [(7, 335, 38), (8, 442, 13)]:
        # Choosing the second high uses one of three twos.
        assert sum(low[:n]) + 2 + 2 * 2 == total
        x = 2
        for k in range(1, period + 1):
            x = turn(x, n, 3)
            assert (x == 2) == (k == period)

    start = multiset_word((0, 0, 3))
    assert start == (1 << 2) + (1 << 4) + (1 << 9)
    x = start
    for k in range(1, 30):
        x = turn(x, 12, 6)
        assert (x == start) == (k == 29)
    assert as_turns(12, multisets(12, 3, 3)) == Counter({29: 21})


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimisation to enable the checks.")
    check_examples()
    for budget in (3, 4, 5):
        total = sum(check_grid(n, budget) for n in range(budget, 36))
        print(f"b={budget}, {budget} to 35 pairs: {total:,} starts checked")
    for pairs, budget in ((7, 3), (8, 3), (8, 4), (10, 5)):
        print(f"({pairs}, {budget}): {sorted(spectrum(pairs, budget).elements())}")
    grids, steps = check_larger_budgets(20)
    print(f"Up to 20 pairs: {steps:,} section returns across {grids} grids")
    triples, steps = check_multisets(20)
    print(f"Up to 20 pairs: {steps:,} multiset returns across {triples} triples (n, r, a)")
