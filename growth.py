"""Longest first returns for disjoint-pair walks. Python 3.10+, see GROWTH.md.

Use one attainable spacing per partition. The maximum calculation never
constructs an n-bit word. Call witness separately to obtain a starting word.
"""

from collections import Counter
from math import gcd, isqrt

from elimination import check_size, lift, restore
from partitions import partitions


def exponent(b):
    """Largest k such that 1+2+...+k fits the budget."""
    if b < 0:
        raise ValueError("Negative budget")
    return (isqrt(8*b + 1) - 1) // 2


def _layers(n, parts):
    """Return (reduced width, extra count) pairs, outside in."""
    if n < 1 or any(x < 1 for x in parts) or tuple(sorted(parts, reverse=True)) != parts:
        raise ValueError("Need a positive width and a decreasing partition")
    counts = Counter(parts)
    h, height = n, len(parts)
    rows = []
    for i in range(1, max(parts, default=0) + 1):
        h += 1 - 2*height
        if h <= 0:
            raise ValueError("This partition has no blocked walk at this width")
        rows.append((h, counts[i]))
        height -= counts[i]
    return rows


def family_max(n, parts):
    """Longest first return in turns for one admissible row partition."""
    length, peaks = 1, 0
    for h, marks in reversed(_layers(n, tuple(parts))):
        length, peaks = lift(length, peaks, h, marks, h if marks else 1)
    return length // gcd(n, length)


def candidates(n, b):
    """Yield (partition, maximum turn period), with None for unblocked walks."""
    check_size(n, b)
    if b == 0:
        yield (), 1
        return
    if 2*b > n:
        yield None, 2
    for first in range(b, max(0, 2*b-n), -1):
        for tail in partitions(b-first, first):
            parts = (first,) + tail
            yield parts, family_max(n, parts)


def longest(n, b):
    return max(t for _, t in candidates(n, b))


def witness(n, b, parts):
    """Construct a word attaining a candidate. Bit zero is visited first."""
    check_size(n, b)
    if parts is None:
        if 2*b <= n:
            raise ValueError("No unblocked walk")
        return sum(1 << i for i in range(0, n, 2))
    parts = tuple(parts)
    if sum(parts) != b:
        raise ValueError("Partition does not sum to the budget")
    rows = _layers(n, parts)
    if not rows:
        return 0
    bits = [0] * rows[-1][0]
    for h, marks in reversed(rows):
        bits = restore(bits, [marks] + [0] * (h-1))
    return int(''.join(map(str, reversed(bits))), 2)


def six_periods(n):
    """Periods of the two contenders at budget six, in order 3+2+1 and 5+1."""
    if n < 10:
        raise ValueError("3+2+1 first appears at ten pairs")
    cubic = (n*(n-1)*(n-9) + 72) // (gcd(n-5, 4) * gcd(n, 72))
    quadratic = ((n+1)**2 - 8) // (gcd(n-3, 4) * gcd(n, 7))
    return cubic, quadratic


if __name__ == "__main__":
    from argparse import ArgumentParser

    parser = ArgumentParser(description="Find the longest return and all winning partitions.")
    parser.add_argument("n", type=int, help="number of pairs")
    parser.add_argument("b", type=int, help="budget of twos")
    parser.add_argument("--witness", action="store_true", help="also construct one start per winner")
    args = parser.parse_args()
    check_size(args.n, args.b)
    best = longest(args.n, args.b)
    print(f"Growth exponent at fixed budget {args.b} is {exponent(args.b)}")
    print(f"Longest first return at {args.n:,} pairs is {best:,} turns")
    for p, t in candidates(args.n, args.b):
        if t == best:
            name = 'unblocked' if p is None else ' + '.join(map(str, p)) or 'empty partition'
            print(name)
            if args.witness:
                w = witness(args.n, args.b, p)
                high = [str(i+1) for i in range(args.n) if (w >> i) & 1]
                print('  High positions (one-based)  ' + (', '.join(high) or 'none'))
