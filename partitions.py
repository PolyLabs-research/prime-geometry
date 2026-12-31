"""Check the partition invariant in PARTITIONS.md against single visits.

A state uses the least significant bit for the next position, as in check.py.
Use partition(word, n, b) on any legal word when n >= 2b-1.
"""

from collections import Counter
from itertools import groupby

from cycle_spectrum import legal, orbits, visit


def scan(word, n, capacity, load):
    """Probe only the n bit positions. Return final load and successful pickups."""
    pickups = 0
    for _ in range(n):
        if word & 1:
            if load < capacity:
                load += 1
                pickups += 1
        elif load:
            load -= 1
        word >>= 1
    return load, pickups


def energy(word, n, b, k):
    """Two scans compute the invariant directly at any point of the cycle."""
    c = scan(word, n, k, 0)[0]
    taken = min(k - c, b - word.bit_count())
    final, pickups = scan(word, n, k, taken)
    assert final == c
    return taken + pickups


def rows(totals):
    heights = [y - x for x, y in zip(totals, totals[1:])]
    assert heights == sorted(heights, reverse=True) and heights[-1] >= 0
    return tuple(sum(h >= i for h in heights) for i in range(1, heights[0] + 1))


def partition(word, n, b):
    """Read a cycle's partition from any legal word without visiting its orbit."""
    if not 1 <= b or n < 2 * b - 1 or not 0 <= word < (1 << n) or word.bit_count() > b:
        raise ValueError("Need a legal word with b >= 1 and n >= 2b-1")
    return rows([energy(word, n, b, k) for k in range(b + 1)])


def signature(word, n, b):
    """Read the row lengths of the partition from a minimum on a visit cycle."""
    a = b - word.bit_count()
    totals = [min(k, a) + scan(word, n, k, 0)[1] for k in range(b + 1)]
    parts = rows(totals)
    assert sum(parts) == b and parts[0] == a
    return parts


def partitions(total, bound):
    if not total:
        yield ()
    for part in range(min(total, bound), 0, -1):
        for tail in partitions(total - part, part):
            yield (part,) + tail


def realise(parts, n):
    """Construct the word with an initial run of zeros and balanced blocks."""
    offset = parts[0]
    x = 0
    for length in parts[1:]:
        x |= ((1 << length) - 1) << offset
        offset += 2 * length
    assert offset <= n
    return x


def check_probes(path, n, b, parts):
    """Begin at a minimum. Follow the closed scan as the front bit moves to the end."""
    for k in range(1, b + 1):
        expected = sum(min(k, part) for part in parts)
        c = 0  # entering the reservoir
        for word in path:
            f = b - word.bit_count()
            taken = min(k - c, f)
            final, pickups = scan(word, n, k, taken)
            assert final == c and pickups + taken == expected
            # Move across the newly emitted bit to the new start of the loop.
            emitted = int((word & 1) == 0 and f > 0)
            c = scan(emitted, 1, k, c)[0]
        assert c == 0


def check_grid(n, b, check_all):
    assert n >= 2 * b - 1
    expected = {realise(p, n): p for p in partitions(b, b)}
    counts = Counter()
    for path in orbits(legal(n, b), lambda x: visit(x, n, b)):
        i = min(range(len(path)), key=lambda j: path[j].bit_count())
        path = path[i:] + path[:i]
        r = path[0].bit_count()
        parts = signature(path[0], n, b)
        counts[parts] += len(path)
        for word in path:
            if check_all:
                assert partition(word, n, b) == parts
            if word.bit_count() == r:
                assert signature(word, n, b) == parts
            if word in expected:
                assert word.bit_count() == r and expected.pop(word) == parts
        if check_all:
            check_probes(path, n, b, parts)
    assert not expected
    assert counts.keys() == set(partitions(b, b))
    return counts


def run_lengths(x):
    return sorted((len(list(g)) for v, g in groupby(bin(x)[2:]) if v == "1"), reverse=True)


def check_collision():
    # Two different run patterns at successive minima of the same orbit.
    start = int("0001101100000"[::-1], 2)
    word, path = start, []
    while word not in path:
        path.append(word)
        word = visit(word, 13, 7)
    assert word == start and len(path) == 66
    assert all(partition(w, 13, 7) == (3, 3, 1) for w in path)
    assert min(w.bit_count() for w in path) == 4
    assert all(w.bit_count() > 4 for w in path[1:8])
    assert path[8] == int("0000011100100"[::-1], 2)
    assert run_lengths(start) == [2, 2] and run_lengths(path[8]) == [3, 1]
    assert signature(start, 13, 7) == signature(path[8], 13, 7) == (3, 3, 1)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimisation to enable the checks.")
    check_collision()
    grids = starts = 0
    for n in range(1, 20):
        for b in range(1, (n + 1) // 2 + 1):
            counts = check_grid(n, b, check_all=n <= 15)
            grids += 1
            starts += sum(counts.values())
            if n == 2 * b - 1:
                print(f"b={b:2}, n={n:2}: {len(counts):2} different partitions")
            if (n, b) == (12, 6):
                print("Starts per partition at 12 pairs and 6 twos:", dict(sorted(counts.items())))
    print(f"Checked {starts:,} starts across {grids} grids. Full probe traces through 15 pairs.")
