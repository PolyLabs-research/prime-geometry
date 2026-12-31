"""Independent orbit checks and worked examples for ELIMINATION.md."""

from collections import Counter, defaultdict
from math import comb, gcd, isqrt

from check import paths, turn
from cycle_spectrum import legal, orbits, spectrum as small_spectrum, visit
from elimination import (blocked_families, layers, period, restore, spectrum,
                         unblocked_visits, visit_spectrum)
from partitions import partition


def word(bits):
    return int(bits[::-1], 2)


def check_cycle(path, n, b, all_words):
    """Compare the entire cycle with the original fixed-order turn."""
    length = len(path)
    turns = length // gcd(length, n)
    for i, w in enumerate(path):
        assert turn(w, n, b) == path[(i + n) % length]
        if all_words or i == 0:
            assert period(w, n, b) == turns, (w, n, b, turns)
    cuts = [x for x in path if not x & 1 and x.bit_count() == b]
    if not cuts:
        assert turns == 2 and layers(path[0], n, b) is None
        return None
    x = cuts[0]
    data = layers(x, n, b)
    heights = [r.height for r in data]
    assert sum(heights) == b and heights == sorted(heights, reverse=True)
    parts = tuple(sum(h >= i for h in heights) for i in range(1, heights[0] + 1))
    assert parts[0] == b - min(w.bit_count() for w in path)
    if n >= 2 * b - 1:
        assert parts == partition(x, n, b)
    reduced = [0] * data[-1].width
    for i, row in reversed(list(enumerate(data, start=1))):
        assert sum(row.gaps) == parts.count(i)
        reduced = restore(reduced, row.gaps)
    assert len(reduced) == n and x == sum(v << i for i, v in enumerate(reduced))
    return parts


def check_grid(n, b, all_words):
    starts = set(legal(n, b))
    assert len(starts) == sum(comb(n, j) for j in range(b + 1))
    families = defaultdict(Counter)
    for path in orbits(starts, lambda x: visit(x, n, b)):
        key = check_cycle(path, n, b, all_words)
        families[key][len(path)] += 1
    assert families.pop(None, Counter()) == unblocked_visits(n, b)
    assert dict(families) == dict(blocked_families(n, b)), (n, b)
    direct = Counter(map(len, orbits(starts, lambda x: turn(x, n, b))))
    assert spectrum(n, b) == direct, (n, b, direct)
    assert direct[2] * 2 == paths(n, b)
    if b in (3, 4, 5):
        assert direct == small_spectrum(n, b)
    return len(starts)


def examples():
    low = [11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 191, 197]
    for p in (x + offset for x in low for offset in (0, 2)):
        assert all(p % d for d in range(2, isqrt(p) + 1))
    assert sum(low) + 2 * 6 == 1301
    for bits, expected in [("0100110011010", 94), ("0010110011010", 47)]:
        start = word(bits)
        assert sum(x + 2 * int(v) for x, v in zip(low, bits)) == 1301
        assert partition(start, 13, 6) == (2, 2, 1, 1)
        assert period(start, 13, 6) == expected
        x = start
        for t in range(1, expected + 1):
            x = turn(x, 13, 6)
            assert (x == start) == (t == expected)
    assert spectrum(12, 6) == Counter({3: 6, 5: 6, 7: 4, 13: 9, 25: 10, 29: 21,
                                      31: 16, 37: 9, 39: 12, 161: 1})
    print("12 pairs, 6 twos:", dict(sorted(spectrum(12, 6).items())))
    high = (2, 4, 5, 8, 9, 10, 14, 15, 16, 17, 18, 24, 25, 26, 27, 28, 29, 30)
    witness = sum(1 << (i - 1) for i in high)
    assert partition(witness, 100, 18) == (7, 5, 3, 2, 1)
    assert period(witness, 100, 18) == 1_190_030_047
    for n, b in [(100, 18), (100, 1), (100, 99), (100, 100)]:
        dist = spectrum(n, b)
        if (n, b) == (100, 18):
            assert (len(dist), max(dist), dist[max(dist)]) == (451, 1_190_030_047, 4)
        count = sum(k * v for k, v in dist.items())
        assert count == sum(comb(n, k) for k in range(b + 1))
        print(f"Predicted ({n}, {b}): {count:,} starts, {dist.total():,} cycles, "
              f"{len(dist)} periods, longest {max(dist):,} with multiplicity {dist[max(dist)]}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimisation to enable the checks.")
    examples()
    grids = starts = 0
    for n in range(1, 19):
        assert spectrum(n, 0) == visit_spectrum(n, 0) == Counter({1: 1})
        for b in range(1, n + 1):
            starts += check_grid(n, b, all_words=n <= 15)
            grids += 1
        if n in (12, 15, 18):
            print(f"Through {n} pairs: {grids} grids and {starts:,} starts checked")
