"""Cross-check GROWTH.md using the original visits and full period census."""

from math import gcd

from check import turn
from cycle_spectrum import legal, orbits, visit
from elimination import blocked_families, layers, period, spectrum
from growth import candidates, exponent, longest, six_periods, witness


def check_families(n, b):
    choices = dict(candidates(n, b))
    expected = dict(blocked_families(n, b))
    assert set(choices) - {None} == expected.keys()
    for parts, best in choices.items():
        x = witness(n, b, parts)
        assert 0 <= x < (1 << n) and x.bit_count() <= b
        assert period(x, n, b) == best
        if parts is None:
            assert layers(x, n, b) is None and best == 2
            continue
        turns = {size // gcd(size, n) for size in expected[parts]}
        assert best in turns and all(best % t == 0 for t in turns)
        rows = layers(x, n, b)
        assert [row.spacing for row in rows] == [
            row.width if parts.count(i) else 1 for i, row in enumerate(rows, 1)]
        assert len(set(parts)) <= exponent(b)
        assert best*n <= (n + len(rows))*n**len(set(parts))
    assert max(choices.values()) == max(spectrum(n, b))
    return len(expected)


def check_direct(n, b):
    words = set(legal(n, b))
    times = [len(path) for path in orbits(words, lambda w: turn(w, n, b))]
    assert max(times) == longest(n, b), (n, b)
    # Check conservation and the physical meaning of D for every blocked cycle.
    for path in orbits(words, lambda w: visit(w, n, b)):
        blocks = sum((w & 1) == 0 and w.bit_count() == b for w in path)
        if not blocks:
            assert len(path) // gcd(n, len(path)) == 2
            continue
        L = len(path)
        R = sum(w & 3 == 1 for w in path)  # the two front bits are 10
        label = layers(path[0], n, b)
        H = label[0].height if label else 0
        assert 2*n*R + L == 2*H*L + blocks
        assert blocks % gcd(n, L) == 0
    return len(words)


def six():
    assert [longest(n, 6) for n in range(6, 10)] == [2, 13, 73, 64]
    upsets = []
    for n in range(10, 1001):
        c, q = six_periods(n)
        all_parts = dict(candidates(n, 6))
        assert c == all_parts[3, 2, 1] and q == all_parts[5, 1]
        assert max(c, q) == max(all_parts.values())
        assert sum(t == max(c, q) for t in all_parts.values()) == 1
        if c < q:
            upsets.append(n)
    assert upsets == [10, 12, 16, 18, 24, 36, 72]
    for n in (72, 73):
        for parts, count in zip(((3, 2, 1), (5, 1)), six_periods(n)):
            x = w = witness(n, 6, parts)
            for i in range(1, count+1):
                w = turn(w, n, 6)
                assert (x == w) == (i == count)
    print("Six twos through 1,000 pairs. Quadratic wins at", upsets)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimisation to enable the checks.")
    grids = [(n,b) for n in range(1, 15) for b in range(n+1)]
    starts = sum(check_direct(n, b) for n, b in grids)
    print(f"Direct simulation matched {len(grids)} grids with {starts:,} starts.")
    checked = sum(check_families(n, b) for n in range(1, 25) for b in range(n+1))
    print(f"Checked maxima, divisibility and witnesses for {checked:,} families through 24 pairs.")
    six()
    assert [exponent(b) for b in (0, 1, 2, 3, 5, 6, 9, 10, 14, 15, 18, 20, 21)] == [
        0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 5, 6]
    large = dict(candidates(100, 18))
    assert len(large) == 385
    assert max(large.values()) == large[7, 5, 3, 2, 1] == 1_190_030_047
    assert spectrum(100, 18)[max(large.values())] == 4
    print("The 385 partitions at 100 pairs give a maximum of 1,190,030,047 turns.")
