"""Check one winning progression per attainable leading candidate.

Each row of winning-widths.txt is a budget followed by widths in
periods.contenders order, i.e. decreasing raw coefficient order. Zero
records no winning residue. Only the three small rows with exceptions
need an exhaustive check. The certified win starts at the listed width
plus 20 joint periods. The same candidate wins at every later repeat.
"""
from argparse import ArgumentParser
from concurrent.futures import ProcessPoolExecutor
from itertools import product
from math import prod
from pathlib import Path

from divisor_periods import components
from growth import candidates
from periods import contenders, local_tables
from quasi import positive_from


def enumerate_residues(b, fs):
    """All possible divisor vectors, combining independent prime coordinates."""
    choices = [set(rows) for rows in local_tables(b, fs).values()]
    assert prod(map(len, choices)) == {2: 2, 5: 24, 9: 2016}[b]
    strict, attainable = set(), set()
    # A rival with a smaller or equal divisor and strictly larger
    # numerator above 2b rules out even a transient win.
    blockers = {2: {}, 5: {3: (1, 2), 4: (2,)}, 9: {6: (0, 3)}}[b]
    for n in range(b, 2*b+1):
        waits = dict(candidates(n, b))
        for i in blockers:
            assert waits.get(fs[i].parts, 0) < max(waits.values())
    for i, js in blockers.items():
        for j in js:
            delta = [x-y for x, y in zip(fs[j].numerator, fs[i].numerator)]
            assert positive_from(delta) <= 2*b+1
    for local in product(*choices):
        ds = [prod(column) for column in zip(*local)]
        for i, js in blockers.items():
            assert min(ds[j] for j in js) <= ds[i]
        d = min(ds)
        winner = ds.index(d)
        attainable.add(winner)
        if ds.count(d) == 1:
            strict.add(winner)
    return strict, attainable


def check(row, show=None):
    b, *widths = row
    fs = contenders(b)
    assert len(widths) == len(fs) == len(set(f.numerator for f in fs))
    if b in (2, 5, 9):
        strict, attainable = enumerate_residues(b, fs)
    else:
        strict = attainable = set(range(len(fs)))

    # Table entry blocks[j][r] is the prime part of divisor j at
    # width r. All remaining factors are at least one, so a rival
    # may be discarded as soon as its partial product exceeds d.
    tables = [blocks for _, blocks in components(b, fs, materialize=True)]
    joint = prod(max(map(len, blocks)) for blocks in tables)
    k = len(fs[0].gaps)
    for i, n in enumerate(widths):
        if i not in attainable:
            assert n == 0, (b, i)
            continue
        assert n > 2*b
        n += 20*joint
        assert n >= 4*b
        d = fs[i].divisor(n)
        assert d == prod(col[i][n % len(col[i])] for col in tables)
        # Certify every same-degree rival with divisor at least d+1
        # and every lower-degree rival, even at this width.
        loss = k*(2*b-k)
        assert n > loss*(d+1) + b*d and n > loss + 2*d
        live = [(j, 1) for j in range(len(fs)) if j != i]
        for blocks in tables:
            live = [(j, v) for j, value in live
                    if (v := value*blocks[j][n % len(blocks[j])]) <= d]
            if not live:
                break
        assert all(v == d and j > i for j, v in live), (b, i, n, live)
        assert bool(live) == (i not in strict), (b, i, n)
        # In the three tie-only cases the eventual numerator order
        # must already apply at this width.
        for j, _ in live:
            delta = [x-y for x, y in zip(fs[i].numerator, fs[j].numerator)]
            assert n >= positive_from(delta)
    if show in attainable:
        start = widths[show] + 20*joint
        print(f'{fs[show].parts} wins at {start} + {joint} t for all integers t >= 0')
    ties = [(b, i) for i in sorted(attainable-strict)]
    never = [(b, i) for i in range(len(fs)) if i not in attainable]
    return len(strict), ties, never


def main():
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--jobs', type=int, default=1)
    ap.add_argument('--example', nargs=2, type=int, metavar=('BUDGET', 'INDEX'),
                    help='check one budget and print a progression for a zero-based index')
    args = ap.parse_args()
    src = Path(__file__).with_name('winning-widths.txt')
    rows = [list(map(int, line.split())) for line in src.read_text().splitlines()]
    assert [r[0] for r in rows] == list(range(1, 191))
    if args.example:
        b, i = args.example
        if not 1 <= b <= len(rows) or not 0 <= i < len(rows[b-1])-1:
            ap.error('budget or candidate index out of range')
        count, ties, never = check(rows[b-1], i)
        if (b, i) in never:
            print(f'{contenders(b)[i].parts} cannot win at any admissible width')
        print(f'{b} twos, {count:,} strict winners')
        print(f'Tie-only winners {ties}, unattainable {never}')
        return
    with ProcessPoolExecutor(max_workers=args.jobs) as pool:
        results = list(pool.map(check, reversed(rows)))
    count = sum(total for total, _, _ in results)
    ties = sorted(x for _, group, _ in results for x in group)
    never = sorted(x for _, _, group in results for x in group)
    assert count == 113203
    assert ties == [(2, 0), (5, 2), (9, 8)]
    assert never == [(5, 3), (5, 4), (9, 6)]
    print(f'{len(rows)} budgets, {count:,} strict winners')
    print(f'Tie-only winners {ties}, unattainable {never}')


if __name__ == '__main__':
    main()
