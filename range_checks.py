"""Certify the 121–190 extension from local periods and raw column witnesses."""

from argparse import ArgumentParser
from csv import DictReader
from math import lcm, prod
from pathlib import Path

from divisor_periods import components
from period_checks import raw_column
from periods import contenders


def verify(row):
    b = int(row['budget'])
    fs = contenders(b)
    assert len(fs) == int(row['candidates']) == len({f.numerator for f in fs})
    sizes = dict(components(b, fs))
    individual = [prod(powers) for powers in zip(*sizes.values())]
    joint = lcm(*individual)
    assert joint == int(row['joint']) == int(row['period']) and int(row['removed']) == 1
    witnesses = dict(tuple(map(int, pair.split('=')))
                     for pair in row['nonzero_witnesses'].split())
    primes = [p for p in sizes if joint % p == 0]
    assert witnesses.keys() <= set(primes)
    assert all(0 < n < joint for n in witnesses.values())

    # The coefficient order breaks ties. Each raw divisor can be evaluated
    # at the residue modulo its own period, even for very large shifts.
    tests = [(witnesses.get(p, 0), joint//p) for p in primes]
    widths = {m for n, shift in tests for m in (n, n+shift)}
    labels = {}
    for i, (f, modulus) in enumerate(zip(fs, individual)):
        cache = {}
        for n in widths:
            r = n % modulus
            if r not in cache:
                cache[r] = raw_column(f.parts, r)[1]
            if n not in labels or cache[r] < labels[n][0]:
                labels[n] = cache[r], i
    for n, shift in tests:
        assert labels[n] != labels[n+shift], (b, n, shift)
    return len(tests), len(fs), sum(labels[n][0] != labels[n+shift][0] for n, shift in tests)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without optimisation to enable checks.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1, help='number of worker processes')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('Use a positive worker count')
    with Path(__file__).with_name('losses-range.csv').open(newline='') as stream:
        rows = list(DictReader(stream))
    assert [int(row['budget']) for row in rows] == list(range(121, 191))
    rows.sort(key=lambda r: -int(r['candidates']))
    if args.jobs == 1:
        results = list(map(verify, rows))
    else:
        from multiprocessing import Pool
        with Pool(args.jobs) as pool:
            results = pool.map(verify, rows, chunksize=1)
    shifts, candidates, strict = map(sum, zip(*results))
    print(f"Verified {shifts:,} shifts for {candidates:,} candidates at budgets 121–190.")
    print(f"{strict:,} witnesses change the minimum divisor itself.")
