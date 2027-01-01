"""Independent checks of the exact recurrence against raw partition offsets."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations

from periods import contenders, triangular
from reading_checks import masks, minimum, readings
from reading_minimum import identifies, optimal
from square_core_checks import costs


def check(args):
    k, r, exhaustive, track = args
    sizes = {}
    fs = contenders(triangular(k)+r)
    entries = masks(fs)
    all_bits = (1 << len(fs))-1
    stats = Counter()
    for j, f in enumerate(fs):
        height, H, V = costs(f)
        V.sort()
        assert k == height and sum(H)+sum(V) == r
        bits = [col[x] for col, x in zip(entries, f.offsets)]
        target = 1 << j

        def isolated(xs):
            candidates = all_bits
            for i in xs:
                candidates &= bits[i]
            return candidates == target

        best = optimal(k, H, V)
        assert isolated(best), (k, H, V, best)
        size = minimum(bits, all_bits ^ target, len(readings(k, H, V)))
        assert len(best) == size, (k, H, V, best, size)
        if track:
            sizes[tuple(H), tuple(V)] = size
        stats['targets'] += 1
        stats['comparisons'] += len(fs)-1
        stats['sharp'] += size == len(H)+len(V)+bool(V)
        if exhaustive:
            first = None
            for n in range(k+1):
                for xs in combinations(range(k), n):
                    unique = isolated(xs)
                    assert identifies(k, H, V, xs) == unique, (k, H, V, xs, unique)
                    if unique and first is None:
                        first = xs
                    stats['sets'] += 1
            assert first == best, (k, H, V, best, first)
    return stats, sizes


def heights(limit, pool):
    # Every larger height is equivalent to 2r by ReadingStable.stable.
    tasks = [(k, r, False, True) for r in range(limit, 0, -1) for k in range(r, 2*r+1)]
    stats = Counter()
    previous = {}
    for (k, r, _, _), (counts, sizes) in zip(tasks, pool.map(check, tasks)):
        stats += counts
        if k > r:
            assert previous.keys() == sizes.keys()
            for (h, v), n in sizes.items():
                old = previous[h, v]
                if old != n:
                    print(f'r={r}, k={k-1} to {k}, H={h}, V={v}, {old} to {n}')
        previous = sizes
    print(f'All heights for each positive surplus through {limit}')
    return stats


def examples():
    """Boundary cases, two changes of minimum and a larger separated target."""
    assert optimal(0, [], []) == ()
    assert optimal(10**15, [], []) == ()
    assert optimal(15, [1], [14]) == (0, 1, 2)
    assert optimal(16, [1], [14]) == (1, 3)
    assert optimal(15, [5, 5], [2, 3]) == (4, 12, 14)
    assert optimal(16, [5, 5], [2, 3]) == (0, 4, 13, 15)
    k = 10**15
    assert optimal(k, [5, 5], [3, 2]) == (0, 4, k-3, k-1)
    group = list(range(2, 31, 2))
    k = 2*sum(group)
    xs = optimal(k, group, group)
    assert len(xs) == 31 and identifies(k, group, group, xs)
    assert all(not identifies(k, group, group, xs[:i]+xs[i+1:]) for i in range(len(xs)))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--height', type=int, default=18)
    parser.add_argument('--sets', type=int, default=8)
    parser.add_argument('--jobs', type=int, default=6)
    parser.add_argument('--surplus', type=int, help='instead vary height through twice each surplus')
    args = parser.parse_args()
    examples()
    with ProcessPoolExecutor(args.jobs) as pool:
        if args.surplus:
            stats = heights(args.surplus, pool)
        else:
            tasks = [(k, r, k <= args.sets, False)
                     for k in range(1, args.height+1) for r in range(k+1)]
            stats = sum((c for c, _ in pool.map(check, reversed(tasks))), Counter())
            print(f'Through height {args.height} with every subset through {min(args.height, args.sets)}')
    for name, total in sorted(stats.items()):
        print(f'{name}  {total:,}')
