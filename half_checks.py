"""Finite checks for HALF.md. Python 3.10+ and a C++17 compiler for --full."""

from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from csv import DictReader
from math import isqrt
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory

from divisor_periods import components, primes_through
from periods import contenders
from square_core import build, longest_run

HERE = Path(__file__).resolve().parent
CSV = HERE / 'half.csv'
HEADER = 'budget,height,surplus,minimum_run,candidates,discarded,primes_checked,largest_required_power'


def valuation(z, p):
    if not z:
        return 32  # larger than twice log2(127² + 2*127)
    w = 0
    while z % p == 0:
        z //= p
        w += 1
    return w


def geometry(k, r, a=0, ones=0, d=0):
    """One possible raise of height a, one repeat d, unit repeats and unit raises."""
    number = r-a-ones-d
    assert min(number, a, ones, d) >= 0
    x = [k*k-i*i + (2*a-1 if i < a else 0) + (number if i == 0 else 0)
         + 2*min(d, k-i) + (2*ones if i < k else 0) for i in range(k+1)]
    g = [1+int(i+1 == a)+(number if i == 0 else 0) for i in range(k)]
    return x, g


def exponent(x, g, n, p):
    vals = [valuation(n-z, p) for z in x]
    return sum(vals)-max([vals[0]] + [a+b-valuation(d, p)
                                     for a, b, d in zip(vals, vals[1:], g)])


def trials(k, r, power):
    """Possible offsets at a prescribed distance. Only positive witnesses count."""
    j = isqrt(power-1)+1
    if j > k:
        delta = power-k*k
        if delta >= r:
            yield 0, 0, delta-r, 0
        else:
            i = 2-delta % 2
            yield i, 0, (delta+i*i)//2, 0
        return
    if j*j == power:
        if j == k:
            yield 2, 0, 2, 0
        else:
            yield 0, 0, r, 0
    for i in range(1, j-1):
        val = i*i+power-j*j
        if val % 2 and i < (val+1)//2 <= min(r, j):
            yield i, (val+1)//2, 0, 0
        if val % 2 == 0 and val > 0 and k-j+val//2 <= min(r, k-i):
            yield i, 0, 0, k-j+val//2


def verified(k, r, p, power):
    for i, a, v, d in trials(k, r, power):
        x, g = geometry(k, r, a, v, d)
        if len(longest_run(x)) < (k+1)//2:
            continue
        n = x[i]
        top = exponent(x, g, n, p)
        if any(exponent(x, g, n+t*(power//p), p) != top for t in range(1, p)):
            return True
    return False


def bridge():
    base = triples = 0
    for k in range(37, 128):
        for p in primes_through(2*k+1):
            if p <= k:
                continue
            t = int(p == 2*k+1)
            j = (p-1)//2-t
            # Unit raises spent on any further surplus do not affect indices >= 1.
            assert any((j*j-i*i+2*a-1) % p == 0
                       for i in range(1, j-1) for a in range(i+1, min(j, k//2-t)+1)), (k, p)
            triples += 1
        for r in range(k+2-(k+1)//2, k+1):
            for p in primes_through(k):
                power = p
                while power*p <= k*k+2*r:
                    power *= p
                assert verified(k, r, p, power), (k, r, p, power)
                base += 1
    print(f'Heights 37–127 passed {base:,} base-power checks and {triples:,} triple checks.')


def excess(f, p, power):
    """Extra period exponent above power, using only distances and size gaps."""
    x = f.offsets
    hits = {}
    for i, xi in enumerate(x):
        w = [valuation(xi-z, p) if z != xi else 0 for z in x]
        a = b = 0
        for j, g in enumerate(f.gaps):
            saved = w[j]+w[j+1]-valuation(g, p)
            if i in (j, j+1):
                a = max(a, saved)
            else:
                b = max(b, saved)
        gain = max(0, b-a-valuation(power, p))
        if gain:
            hits.setdefault(xi % power, []).append(gain)
    return max((max(v) if max(v) > 1 else int(len(v) < p)
                for v in hits.values()), default=0)


def cross_check():
    fs = contenders(64)
    local = dict(components(64, fs))[3]
    carriers = [f for f, power in zip(fs, local) if power == 3**7]
    assert len(carriers) == 2 and max(local) == 3**7
    assert all(len(longest_run(f.offsets)) == 5 for f in carriers)
    assert max(p for f, p in zip(fs, local) if len(longest_run(f.offsets)) >= 6) == 3**6
    for f in carriers:
        assert f.offsets[3] == 108 and f.offsets[9:] == (27, 0)
        assert excess(f, 3, 81) == 3
        assert valuation(f.divisor(108), 3) == valuation(f.divisor(837), 3)+1
    # Check the closed formula against the separate residue-tree method.
    tests = 0
    for b in range(1, 78):
        fs = contenders(b)
        k = len(fs[0].gaps)
        for p, sizes in components(b, fs):
            power = p
            while power*p <= 2*b-k:
                power *= p
            for f, local in zip(fs, sizes):
                assert p**excess(f, p, power) == max(1, local//power)
                tests += 1
    print(f'Compared {tests:,} excess exponents with local residue tables.')
    for k in range(1, 11):
        for a in range(k+1):
            for d in range(k-a+1):
                for ones in range(k-a-d+1):
                    x, g = geometry(k, k, a, ones, d)
                    f = build(k, [a]+[1]*(k-a-ones-d), [d]+[1]*ones)
                    assert tuple(x) == f.offsets and tuple(g) == f.gaps


def replay(jobs, write):
    with TemporaryDirectory() as directory:
        exe = Path(directory) / 'half'
        run(['c++', '-O3', '-std=c++17', str(HERE/'half_period.cpp'), '-o', str(exe)], check=True)

        def test(kr):
            k, r = kr
            return check_output([str(exe), str(k), str(r)], text=True)

        tasks = [(k, r) for k in range(1, 37) for r in range(k+1)]
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            lines = list(pool.map(test, reversed(tasks)))
    data = HEADER+'\n'+''.join(reversed(lines))
    if write:
        CSV.write_text(data)
    else:
        assert data == CSV.read_text()


def counts():
    # The number of cost pairs is the convolution of ordinary partition counts.
    parts = [1]+[0]*36
    for size in range(1, 37):
        for n in range(size, 37):
            parts[n] += parts[n-size]
    with CSV.open(newline='') as stream:
        rows = list(DictReader(stream))
    with (HERE/'displaced.csv').open(newline='') as stream:
        old = list(DictReader(stream))
    assert len(rows) == 702 and len(old) == 190
    total = dropped = 0
    for b, row in enumerate(rows, 1):
        k, r = int(row['height']), int(row['surplus'])
        assert int(row['budget']) == b == k*(k+1)//2+r and 0 <= r <= k <= 36
        assert int(row['minimum_run']) == (k+1)//2
        n, short = int(row['candidates']), int(row['discarded'])
        assert n == sum(parts[i]*parts[r-i] for i in range(r+1))
        if b <= len(old):
            assert n-short == int(old[b-1]['qualifying'])
        if k+1-r >= (k+1)//2:
            assert short == 0
        total += n
        dropped += short
    print(f'{len(rows)} budgets, {total:,} candidates, {dropped:,} below the cutoff.')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without optimisation to enable checks.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--full', action='store_true', help='replay all 702 budgets with C++17')
    parser.add_argument('--write', action='store_true', help='replace the CSV after a successful replay')
    args = parser.parse_args()
    if args.jobs < 1 or (args.write and not args.full):
        parser.error('Use a positive worker count and only use --write with --full')
    if args.full:
        replay(args.jobs, args.write)
    counts()
    cross_check()
    bridge()
