"""How long a square stretch can we require while retaining the combined period?"""

import io
from argparse import ArgumentParser
from csv import DictWriter
from math import prod
from pathlib import Path

from displaced_checks import survey
from divisor_periods import components
from periods import contenders, exponent
from square_core import longest_run
from square_core_checks import costs


def unshifted(offsets):
    """Longest interval on which x_i + i² is constant, at any centre."""
    best = length = 1
    for i, (x, y) in enumerate(zip(offsets, offsets[1:])):
        length = length+1 if x-y == 2*i+1 else 1
        best = max(best, length)
    return best


def analyse(row):
    b, period, joint = row
    k = exponent(b)
    fs = contenders(b)
    stats = []
    for f in fs:
        _, h, v = costs(f)
        stats.append((len(longest_run(f.offsets)), unshifted(f.offsets),
                      max(v, default=0), max(h+v, default=0)))
    threshold = (k+1)//2
    used = [i for i, (length, *_rest) in enumerate(stats) if length >= threshold]
    plain = [i for i, (_, length, *_rest) in enumerate(stats) if length >= threshold]
    big = [i for i, (_, _, d, _) in enumerate(stats) if 2*d > k]
    small = [i for i, (_, _, _, m) in enumerate(stats) if m <= 2]
    data = {}
    for q, sizes in components(b, fs):
        largest = max(sizes)
        if largest == 1:
            continue
        choices = [s for s, t in zip(stats, sizes) if t == largest]
        def maximum(indices):
            return max((sizes[i] for i in indices), default=1)
        data[q] = (largest, max(s[0] for s in choices), max(s[1] for s in choices),
                   maximum(used), maximum(plain), maximum(big), maximum(small))
    assert prod(item[0] for item in data.values()) == joint
    cap = min((item[1] for item in data.values()), default=k+1)
    unshifted_cap = min((item[2] for item in data.values()), default=k+1)
    assert cap >= threshold and joint == prod(item[3] for item in data.values())
    missing = [q for q, item in data.items() if item[5] < item[0]]
    residual = [q for q in missing if data[q][6] < data[q][0]]
    if b == 19:
        sizes = dict(components(b, fs))[11]
        assert [(f.parts, stats[i][:2]) for i, (f, t) in enumerate(zip(fs, sizes)) if t == 121] == [
            ((5, 4, 4, 3, 2, 1), (5, 2))]
        assert max(sizes) == 121 and max(sizes[i] for i in plain) == 11
        n = 39818072000957250
        def results(width):
            return sorted((f.divisor(width), f.parts) for f in fs)
        assert joint == 166786103592108000 == period
        assert results(n)[0] == (1980, (5, 4, 4, 3, 2, 1))
        assert results(n+joint//11)[0] == (2640, (6, 4, 3, 2, 2, 1, 1))
    if b in (64, 65):
        sizes = dict(components(b, fs))[3]
        assert sum(t == 3**7 for t in sizes) == 2 and max(sizes) == 3**7
        assert max(t for s, t in zip(stats, sizes) if s[0] >= 6) == 3**6
    if b == 187:
        assert missing == [5, 7, 17, 37, 53, 59, 61, 233, 257] and residual == [5]
        assert [data[q][0] for q in missing] == [5**5, 7**5, 17**3, 37**2, 53**2, 59**2, 61**2, 233, 257]
        assert all(data[q][5]*q == data[q][0] for q in missing)
    return dict(budget=b, height=k, candidates=len(fs), threshold=threshold,
                qualifying=len(used), longest_cutoff=cap, unshifted_cutoff=unshifted_cap,
                limiting_primes=' '.join(str(q) for q, item in data.items() if item[1] == cap),
                unshifted_loss=joint//prod(item[4] for item in data.values()),
                joint_over_winner=joint//period, prime_count=len(data), large_repeat_count=len(big),
                large_repeat_misses=' '.join(map(str, missing)),
                still_missing_with_costs_at_most_two=' '.join(map(str, residual)))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without optimisation to enable checks.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--write', action='store_true', help='regenerate the reference CSV')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('Use a positive worker count')
    inputs = list(survey())
    assert [row[0] for row in inputs] == list(range(1, 191))
    if args.jobs == 1:
        rows = list(map(analyse, inputs))
    else:
        from multiprocessing import Pool
        with Pool(args.jobs) as pool:
            rows = pool.map(analyse, inputs[::-1], chunksize=1)[::-1]
    output = io.StringIO()
    writer = DictWriter(output, fieldnames=rows[0].keys(), lineterminator='\n')
    writer.writeheader()
    writer.writerows(rows)
    path = Path(__file__).with_name('displaced.csv')
    if args.write:
        path.write_text(output.getvalue())
    else:
        assert path.read_text() == output.getvalue()
    assert [r['budget'] for r in rows if r['unshifted_loss'] > 1] == [19]
    assert [r['budget'] for r in rows if 2*r['longest_cutoff'] < r['height']+1] == [64, 65]
    assert [r['budget'] for r in rows if r['longest_cutoff'] > r['unshifted_cutoff']] == [
        19, 25, 98, 99, 113, 129]
    print('All 190 combined periods survive the rounded-down half-length cutoff.')
    print('The unshifted test falls short at', [r['budget'] for r in rows if r['unshifted_loss'] > 1])
    print('Rounding up fails at', [r['budget'] for r in rows if 2*r['longest_cutoff'] < r['height']+1])
