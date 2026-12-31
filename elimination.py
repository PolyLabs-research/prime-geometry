"""Predict exact visit and turn periods for any number of disjoint pairs.

Python 3.10+, standard library only. See ELIMINATION.md for the proof.
A word uses its low bit for the first visit, as in check.py. The spectrum
functions count cycles. They do not generate the legal starts.
"""

from collections import Counter
from dataclasses import dataclass
from functools import lru_cache
from math import comb, gcd, lcm

from check import paths
from cycle_spectrum import as_turns, visit
from partitions import partitions


@dataclass(frozen=True)
class Layer:
    """Number deleted, length of reduced queue, and extra pair counts."""

    height: int
    width: int
    gaps: tuple[int, ...]

    @property
    def spacing(self):
        """Length of the shortest block repeated to make this gap list."""
        return next(d for d in range(1, self.width + 1)
                    if self.width % d == 0 and self.gaps[:d] * (self.width // d) == self.gaps)


def check_size(n, b):
    if not 0 <= b <= n or n == 0:
        raise ValueError("Need n > 0 and 0 <= b <= n")


def layers(word, n, b):
    """Return the layers at a blocked zero, or None if every visit flips.

    At most 2n visits find a block or settle the latter case. After that
    each deletion uses only the shorter word, with one terminal zero.
    """
    check_size(n, b)
    if not 0 <= word < (1 << n) or word.bit_count() > b:
        raise ValueError("Illegal starting word")
    for _ in range(2 * n):
        if (word & 1) == 0 and word.bit_count() == b:
            break
        word = visit(word, n, b)
    else:
        return None

    result = []
    bits = [(word >> j) & 1 for j in range(n)]
    while b:
        # The first appended zero belongs to the pass. The second is a
        # sentinel, the right neighbour of the last gap. It always survives.
        extended = bits + [0, 0]
        reduced = [0]
        gaps = []
        j = 1
        while j < len(extended):
            count = 0
            while extended[j:j + 2] == [1, 0]:
                count += 1
                j += 2
            right = extended[j]
            # The reduced join 10 forces one insertion in this gap.
            gaps.append(count - int(reduced[-1] == 1 and right == 0))
            if j < len(extended) - 1:
                reduced.append(right)
            j += 1
        height = (len(bits) + 1 - len(reduced)) // 2
        assert 0 < height <= b and min(gaps) >= 0
        assert len(gaps) == len(reduced) and sum(reduced) == b - height
        result.append(Layer(height, len(reduced), tuple(gaps)))
        b -= height
        bits = reduced
    return result


def restore(reduced, gaps):
    """Undo one deletion at a blocked zero. Give the reduced bits in visit order."""
    if not reduced or reduced[0] or len(gaps) != len(reduced) or min(gaps) < 0:
        raise ValueError("Need a leading zero and one nonnegative count per gap")
    word = [0]
    for left, right, count in zip(reduced, reduced[1:] + [0], gaps):
        word.extend([1, 0] * (count + int(left == 1 and right == 0)))
        word.append(right)
    # The last zero is a sentinel after the slots. The preceding zero is
    # the extra bit appended before deletion, even if a pair consumed it.
    assert word[-2:] == [0, 0]
    if len(word) == len(reduced) + 1:
        raise ValueError("At least one mandatory or extra insertion is required")
    return word[:-2]


def lift(length, peaks, width, marks, spacing):
    """One least period of the synchronised reduced stream and gap pattern."""
    joint = lcm(length, spacing)
    assert joint * marks % width == 0
    inserted = (joint // length) * peaks + (joint * marks) // width
    return joint + 2 * inserted, inserted


def period(word, n, b):
    """Least number of complete turns from one legal start, without tracing its cycle."""
    data = layers(word, n, b)
    if data is None:
        return 2
    length, peaks = 1, 0
    for row in reversed(data):
        length, peaks = lift(length, peaks, row.width, sum(row.gaps), row.spacing)
    return length // gcd(n, length)


@lru_cache(maxsize=None)
def patterns(width, marks):
    """Pairs (least spacing period, number of indexed weak compositions)."""
    if not marks:
        return ((1, 1),)
    primitive = {}
    for copies in range(gcd(width, marks), 0, -1):
        if width % copies or marks % copies:
            continue
        d, total = width // copies, marks // copies
        fixed = comb(total + d - 1, d - 1)
        primitive[d] = fixed - sum(v for k, v in primitive.items() if d % k == 0)
        assert primitive[d] >= 0 and primitive[d] % d == 0
    return tuple((d, count) for d, count in primitive.items() if count)


def blocked_family(n, parts):
    """Counter of visit periods with a block for one partition of the budget."""
    if not parts:
        return Counter({1: 1})
    if n + parts[0] <= 2 * sum(parts):
        return Counter()
    counts = Counter(parts)
    width = n
    height = len(parts)
    levels = []
    # Column i contains every part of size i or larger.
    for size in range(1, parts[0] + 1):
        width += 1 - 2 * height
        levels.append((width, counts[size]))
        height -= counts[size]
    # Keys are (least visit period, number of 10s per visit period).
    states = Counter({(1, 0): 1})
    for width, marks in reversed(levels):
        above = Counter()
        for (length, peaks), number in states.items():
            for d, indexed in patterns(width, marks):
                copies, rem = divmod(length * indexed, lcm(length, d))
                assert rem == 0
                above[lift(length, peaks, width, marks, d)] += number * copies
        states = above
    result = Counter()
    for (length, _), number in states.items():
        result[length] += number
    return result


def unblocked_visits(n, b):
    """Count complemented streams by least visit period, including smaller periods."""
    exact = {}
    if 2 * b > n:
        for d in range(1, n + 1):
            if n % d or (n // d) % 2 == 0:
                continue
            budget = b - (n - d) // 2
            fixed = 2 ** d if budget >= d else paths(d, budget)
            exact[d] = fixed - sum(v for k, v in exact.items() if d % k == 0)
            assert exact[d] >= 0 and exact[d] % (2 * d) == 0
    return Counter({2 * d: v // (2 * d) for d, v in exact.items() if v})


def blocked_families(n, b):
    """Nonempty blocked families indexed by their partition, in decreasing order."""
    check_size(n, b)
    if b == 0:
        yield (), Counter({1: 1})
        return
    # Only partitions with largest part strictly above 2b-n can have a block.
    for first in range(b, max(0, 2 * b - n), -1):
        for tail in partitions(b - first, first):
            parts = (first,) + tail
            yield parts, blocked_family(n, parts)


def visit_spectrum(n, b):
    check_size(n, b)
    result = unblocked_visits(n, b)
    for _, family in blocked_families(n, b):
        result.update(family)
    return result


def spectrum(n, b):
    """Map each least turn period to its cycle multiplicity for all n,b."""
    check_size(n, b)
    result = Counter()
    for _, family in blocked_families(n, b):
        result.update(as_turns(n, family))
    if 2 * b > n:
        # Every remaining start is unblocked and has turn period two.
        total = sum(comb(n, k) for k in range(b + 1))
        remaining = total - sum(size * count for size, count in result.items())
        assert remaining > 0 and remaining % 2 == 0
        result[2] += remaining // 2
    return result
