"""Check the one-extra-two theorem and the finite survey. See LOSSES.md."""

from fractions import Fraction
from math import gcd, lcm, prod
from pathlib import Path
import csv

from divisor_periods import components, joint_period, prime_part, primes_through
from period_checks import check_nine, check_reduction, raw_column
from periods import contenders, extra_candidates, local_tables, predict, shortest_period
from quasi import shortest


def check_extra(k):
    """Two lists of offsets. Certify that each changing p-part can win."""
    a, b = extra_candidates(k)
    assert a.offsets == (k*k+1, *(k*k-i*i for i in range(1, k+1)))
    assert b.offsets == (*(k*k+2-i*i for i in range(k)), 0)
    assert a.gaps == (2,) + (1,)*(k-1) and b.gaps == (1,)*k
    assert a.numerator[-2] - b.numerator[-2] == 2*k-1
    if k == 1:
        assert [(a.divisor(n), b.divisor(n)) for n in (0, 1)] == [(2, 1), (1, 1)]
        return
    widths = sorted(set(a.offsets + b.offsets + tuple(range(6))))
    values = [(a.divisor(n), b.divisor(n)) for n in widths]
    for f, pairs in [(a, values), (b, [(y, x) for x, y in values])]:
        # All other odd primes can be set to have target part one.
        gains = {q: max(Fraction(prime_part(y, q), prime_part(x, q)) for x, y in pairs)
                 for q in primes_through(31)}
        total = prod(gains.values())
        maximum = lcm(*(x for n, (x, _) in zip(widths, pairs) if n in f.offsets))
        remaining = maximum
        for p in primes_through(k*k+2):
            if remaining % p:
                continue
            power = prime_part(remaining, p)
            assert total/gains.get(p, 1) > power//p, (k, f.parts, p)
            remaining //= power
        assert remaining == 1


def check_tail():
    # Base and inductive step of (3/2)^k > 675*k^10, k >= 144.
    assert 3**144 > 675 * 144**10 * 2**144
    assert 3 * 144**10 > 2 * 145**10


def check_components():
    # Independently enumerate every residue of the old prime-power bounds.
    for b in range(1, 29):
        fs = contenders(b)
        by_prime = dict(components(b, fs, materialize=True))
        for p in primes_through(2*b):
            m = p
            while m*p <= 2*b:
                m *= p
            for i, f in enumerate(fs):
                h = prime_part(f.modulus(), p)
                values = [gcd(raw_column(f.parts, n)[1], h) for n in range(min(m*m, h))]
                block = by_prime[p][i] if p in by_prime else (1,)
                assert tuple(shortest(values)) == block, (b, p, i)


def check_switch(b, fs, period, n):
    """The concrete comparison at the saved shift in the survey."""
    target, expected = {43: (98, (25000, 55000, 125000)),
                        44: (144, (75000, 109760, 375000))}[b]
    rows = local_tables(b, fs)[5]
    assert len(rows) == 625
    changes = {(i, r % 125) for r, row in enumerate(rows)
               for i, d in enumerate(row) if rows[r % 125][i] != d}
    assert changes == {(target, 75)}
    assert [row[target] for row in rows[75::125]] == [15625] + [3125]*4
    left = [raw_column(f.parts, n)[1] for f in fs]
    right = [raw_column(f.parts, n+period//5)[1] for f in fs]
    a, c = left.pop(target), right.pop(target)
    assert left == right and (a, min(left), c) == expected


def check_survey():
    # For the three reductions, certify the shorter upper bounds directly.
    check_nine(False)
    check_reduction(26, 19, 44, [1, 13, 16, 20, 27], 600, Fraction(620, 729))
    check_reduction(27, 41, 46, [0, 5, 15, 32, 33], 1152, Fraction(7163, 7290))
    drops = {9: 7, 26: 3, 27: 3}
    count = 0
    with Path(__file__).with_name("losses.csv").open() as stream:
        data = list(csv.DictReader(stream))
    assert [int(row["budget"]) for row in data] == list(range(1, 106))
    for row in data:
        b = int(row["budget"])
        fs = contenders(b)
        assert len(fs) == len(set(f.numerator for f in fs)) == int(row["candidates"])
        joint = joint_period(b, fs)
        period = int(row["period"])
        assert joint == int(row["joint"]) == period * drops.get(b, 1)
        assert int(row["removed"]) == drops.get(b, 1)
        if b <= 36:
            assert period == predict(b).period
        if len(fs) <= 2:
            assert period == shortest_period(b)

        # The omitted witnesses in the file are all at residue zero.
        saved = dict(tuple(map(int, item.split("="))) for item in row["nonzero_witnesses"].split())
        if b in (43, 44):
            check_switch(b, fs, period, saved[5])

        def label(n):
            return min((raw_column(f.parts, n)[1], i) for i, f in enumerate(fs))

        zero = label(0)
        remainder = period
        for p in primes_through(2*b):
            if period % p:
                continue
            n = saved.pop(p, 0)
            assert 0 <= n < period
            assert (label(n) if n else zero) != label(n+period//p), (b, p, n)
            count += 1
            remainder //= prime_part(remainder, p)
        assert not saved and remainder == 1
    print(f"Verified {count} failed shifts for budgets 1 through 105. Reductions {drops}.")


if __name__ == "__main__":
    from argparse import ArgumentParser
    if not __debug__:
        raise SystemExit("Run without optimisation to enable checks.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--theorem-only", action="store_true", help="skip the finite survey")
    args = parser.parse_args()
    for k in range(1, 144):
        check_extra(k)
    check_tail()
    print("Checked both one-extra-two candidates through k = 143 and the tail inequality.")
    if not args.theorem_only:
        check_components()
        print("Divisor periods agree with exhaustive prime-power tables through 28 twos.")
        check_survey()
