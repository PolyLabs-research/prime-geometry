"""Check height profiles against raw offsets and larger targeted examples."""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

from minimum_checks import check
from reading_minimum import optimal
from reading_profile import possible_rise, profile, stable_from
from repeat_windows import partitions


def check_height(pair):
    k, r = pair
    # check() builds raw partition offsets, finds a minimum via set cover
    # and independently checks the shortest path for the same target.
    stats, values = check((k, r, False, True))
    for (h, v), size in values.items():
        curve = profile(h, v)
        assert curve.minimum(k) == size, (h, v, k, size, curve)
        if k == r and curve.change:
            stats['rises' if curve.initial < curve.final else 'falls'] += 1
    return stats


def eligible(through):
    """Enumerate every candidate for an increase through a given surplus.

    Removing b,b and d-1,d leaves u extra units. The condition
    3b+d-2 > 2b+2d-1+u is exactly u <= b-d-2.
    """
    for d in range(3, through//2+1):
        for b in range(d+2, through//2+1):
            free = min(b-d-2, through-2*b-2*d+1)
            for a in range(free+1):
                for h in partitions(a, a):
                    for s in range(free-a+1):
                        for v in partitions(s, d-3):
                            yield h+(b, b), v+(d-1, d)


def check_candidate(pair):
    h, v = pair
    curve = profile(h, v)
    step = possible_rise(h, v)
    assert step is not None
    assert curve.change in (None, step)
    for k in {step-1, step+1, 2*curve.surplus}:
        assert len(optimal(k, h, v)) == curve.minimum(k), (h, v, k)
    return Counter({'eligible': 1, 'increases' if curve.change else 'constant': 1})


def check_extremes():
    assert profile([], []).minimum(0) == 0
    assert profile([1], []).minimum(10**9) == 1
    for r in range(2, 101):
        stop = stable_from(r)
        if stop == r+1:
            h, v = [1], [r-1]
        elif r % 2:
            h, v = [(r-5)//2]*2, [2, 3]
        else:
            h, v = [1]+[(r-6)//2]*2, [2, 3]
        target = profile(h, v)
        assert target.surplus == r and target.change == stop, (h, v, target)
    for h, v, step in [([9, 9], [2, 3], 28), ([2, 8, 8], [2, 3], 25),
                       ([1, 1, 8, 8], [2, 3], None), ([1], [22], 24)]:
        assert profile(h, v).change == step


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--surplus', type=int, default=15)
    parser.add_argument('--eligible', type=int, default=42)
    parser.add_argument('--jobs', type=int, default=6)
    args = parser.parse_args()
    tasks = [(k, r) for r in range(args.surplus, 0, -1) for k in range(r, 2*r+1)]
    check_extremes()
    with ProcessPoolExecutor(args.jobs) as pool:
        print('Raw offset checks through surplus', args.surplus, flush=True)
        print(sum(pool.map(check_height, tasks), Counter()), flush=True)
        print('Targeted checks through surplus', args.eligible, flush=True)
        print(sum(pool.map(check_candidate, eligible(args.eligible), chunksize=8), Counter()))
