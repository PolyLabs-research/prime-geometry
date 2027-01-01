"""Exact minimum late readings for a known repeat total.

Each tuple (lo, hi) returned by windows is an inclusive interval of
integer caps. Hit every interval, in any order, to identify the repeats.
For a staircase of height k the corresponding offset position is k-cap.
"""

from collections import Counter
from math import prod


def windows(repeats):
    """Disjoint intervals, computed directly from the support and counts."""
    count = Counter(repeats)
    if any(x < 1 for x in count):
        raise ValueError('Repeat sizes must be positive.')
    support = {0, *count}
    previous = 0
    for d in sorted(count):
        if previous+1 < d:
            yield previous+1, d-1
        if count[d] >= 2 or (d-1 in support and d+1 in support):
            yield d, d
        elif (d-1 not in support and count[d+1] == 1 and d+2 not in support):
            yield d, d+1
        previous = d


def summary(repeats):
    """Minimum count, a smallest sample, and the number of smallest samples."""
    blocks = list(windows(repeats))
    return len(blocks), [lo for lo, _ in blocks], prod(hi-lo+1 for lo, hi in blocks)


def partitions(n, cap):
    if n == 0:
        yield ()
    for d in range(1, min(n, cap)+1):
        for tail in partitions(n-d, d):
            yield (d,)+tail


def signature(v, total):
    return tuple(sum(min(d, j) for d in v) for j in range(1, total))


def check(total):
    """Compare the predicted minimal disagreement sets with every rival.

    Any alternative repeat list differs on an entire predicted window.
    Conversely, every single window is the exact set of differences for
    some rival. Together these assertions check every subset of caps.
    """
    targets = list(partitions(total, total))
    signatures = [signature(v, total) for v in targets]
    assert len(set(signatures)) == len(targets)
    for v, f in zip(targets, signatures):
        blocks = list(windows(v))
        assert all(0 < lo <= hi < total for lo, hi in blocks)
        assert all(a[1] < b[0] for a, b in zip(blocks, blocks[1:]))
        masks = [2**hi - 2**(lo-1) for lo, hi in blocks]
        required = set(masks)
        for g in signatures:
            if g == f:
                continue
            delta = sum(1 << j for j, (x, y) in enumerate(zip(f, g)) if x != y)
            assert any(delta & b == b for b in masks), (v, g, blocks)
            required.discard(delta)
        assert not required, (v, required)
    return len(targets), len(targets)*(len(targets)-1)


if __name__ == '__main__':
    from argparse import ArgumentParser
    from concurrent.futures import ProcessPoolExecutor
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--through', type=int, default=20)
    parser.add_argument('--jobs', type=int, default=4)
    args = parser.parse_args()
    with ProcessPoolExecutor(args.jobs) as pool:
        result = list(pool.map(check, range(args.through, -1, -1)))
    n, pairs = map(sum, zip(*result))
    print(f'{n:,} targets and {pairs:,} rivals through total {args.through}.')
