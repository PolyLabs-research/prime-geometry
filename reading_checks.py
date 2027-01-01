"""Exact identification by raw offset readings at a fixed height and surplus.

The proposed target determines which entries to read. Rivals always
include all leading partitions at the same budget, with arbitrary lists.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor
from itertools import combinations

from periods import contenders, triangular
from square_core import build
from square_core_checks import costs


def separated(group):
    return all(y-x >= 2 for x, y in zip([0]+group, group))


def readings(k, raises, repeats):
    """Construct a certificate. Each input list is in increasing order."""
    if not raises and not repeats:
        return []
    if not repeats:
        # Descend from the largest raise. For tied sizes test both sides.
        chosen = {x-1 for x in raises}
        chosen.update(x for x, m in Counter(raises).items() if m >= 2)
    elif len(raises) == 1:
        chosen = {raises[0]-1, raises[0]}
    else:
        chosen = {0, *raises}
    if repeats:
        chosen.add(k-1)
        for x, y in zip(repeats, repeats[1:]):
            chosen.add(k-x-(x < y))
    return sorted(chosen)


def witnesses(raises, repeats):
    """Rivals for the lower bound, one per disjoint window."""
    for group, left in [(raises, True), (repeats, False)]:
        for i, x in enumerate(group):
            if not i:
                changed = [1, x-1] + group[1:]
            else:
                changed = group[:i-1]+[group[i-1]+1, x-1]+group[i+1:]
            yield (changed, repeats) if left else (raises, changed)
    if repeats:
        yield raises[:-1]+[(raises[-1] if raises else 0)+1], repeats[:-1]+[repeats[-1]-1]


def masks(fs):
    """For each position and reading, store the candidates matching it."""
    entries = [defaultdict(int) for _ in fs[0].offsets[:-1]]
    for j, f in enumerate(fs):
        for col, value in zip(entries, f.offsets):
            col[value] |= 1 << j
    return entries


def minimum(matches, rivals, upper):
    """Exhaustively minimise readings by branching on a surviving rival."""
    best = upper

    def visit(left, depth):
        nonlocal best
        if not left:
            best = min(best, depth)
            return
        if depth+1 >= best:
            return
        # Every solution must distinguish this particular rival.
        pivot = left & -left
        next_sets = {left & m for m in matches if not (pivot & m)}
        kept = []
        for group in sorted(next_sets, key=int.bit_count):
            if any(group & prev == prev for prev in kept):
                continue
            kept.append(group)
            visit(group, depth+1)
            if depth+1 >= best:
                break

    visit(rivals, 0)
    return best


def survey(k):
    counts = Counter()
    for r in range(k+1):
        fs = contenders(triangular(k)+r)
        entries = masks(fs)
        all_bits = (1 << len(fs))-1
        for j, f in enumerate(fs):
            height, h, v = costs(f)
            v = sorted(v)
            assert height == k and sum(h)+sum(v) == r
            bits = [col[x] for col, x in zip(entries, f.offsets)]
            chosen = readings(k, h, v)
            limit = len(h)+len(v)+bool(v)
            assert len(chosen) <= limit
            left = all_bits
            for i in chosen:
                assert 0 <= i < k
                left &= bits[i]
            assert left == 1 << j, (k, h, v, chosen)
            size = minimum(bits, all_bits ^ (1 << j), len(chosen))
            assert size <= len(chosen)
            counts['targets'] += 1
            counts['comparisons'] += len(fs)-1
            counts['sharp' if size == limit else 'shorter'] += 1
            if v:
                counts['with_repeats'] += 1
                if size == limit:
                    counts['attain_with_repeats'] += 1
            if separated(h) and separated(v):
                assert size == limit, (k, h, v, size, limit)
                used = set()
                windows = 0
                for hh, vv in witnesses(h, v):
                    x = build(k, hh, vv).offsets
                    diff = {i for i in range(k) if f.offsets[i] != x[i]}
                    assert diff and not diff & used
                    used.update(diff)
                    windows += 1
                assert windows == limit
                counts['separated'] += 1
            if len(h) >= 2 and len(v) >= 2 and len(set(h+v)) == 1:
                assert size == (2 if h[0] == 1 else 4)
                counts['constant'] += 1
    return counts


def example():
    """Two splits with the same height, surplus, counts and cost totals."""
    k = 24
    fs = contenders(324)
    assert len(fs) == 94235
    rows = []
    for group, need in [([2, 4, 6], 7), ([4, 4, 4], 4)]:
        target = build(k, group, group)
        samples = readings(k, group, group)
        assert len(samples) == need
        remaining = fs
        sizes = []
        for i in samples:
            remaining = [f for f in remaining if f.offsets[i] == target.offsets[i]]
            sizes.append(len(remaining)-1)
        assert remaining == [target]
        if need == 7:
            assert sizes == [13945, 2739, 372, 76, 9, 1, 0]
        else:
            assert sizes == [13945, 76, 33, 0]
        # Independent exact minimum by the inclusion-minimal difference sets.
        diffs = set()
        for f in fs:
            if f != target:
                diffs.add(sum(1 << i for i in range(k) if f.offsets[i] != target.offsets[i]))
        minimal = []
        for m in sorted(diffs, key=int.bit_count):
            if not any(other & m == other for other in minimal):
                minimal.append(m)
        assert 0 not in minimal
        for subset in combinations(range(k), need-1):
            mask = sum(1 << i for i in subset)
            assert any(mask & d == 0 for d in minimal)
        readings_at = [target.offsets[i] for i in samples]
        print(f'324 twos, {group} on both sides. Positions {samples}, '
              f'offsets {readings_at}, rivals left {sizes}.', flush=True)
        rows.append((group, samples, readings_at, sizes))
    return rows


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--example', action='store_true', help='only compare the two targets at 324')
    args = parser.parse_args()
    example()
    if not args.example:
        counts = Counter()
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            for part in pool.map(survey, range(18, 0, -1)):
                counts.update(part)
        assert counts == dict(targets=113208, comparisons=529146528, sharp=3950,
                              shorter=109258, with_repeats=107030, attain_with_repeats=3252,
                              separated=3088, constant=792)
        print(f'{counts["targets"]:,} exact minima through height 18, '
              f'{counts["comparisons"]:,} ordered comparisons.')
        print(f'{counts["sharp"]:,} attain the bound, including all '
              f'{counts["separated"]:,} separated targets.')
        print(f'{counts["attain_with_repeats"]:,} of {counts["with_repeats"]:,} targets '
              'with repeats need h+v+1 readings.')
