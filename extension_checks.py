"""Additional survey and checks of the offset identities used in BAND.md."""
import csv
from math import prod
from pathlib import Path

from divisor_periods import joint_period, prime_part, primes_through
from period_checks import raw_column
from periods import contenders, triangular


def check_structure():
    """Test the offset formulas, neighbourhood bound and prime allocations."""
    from collections import Counter, defaultdict
    from math import lcm
    from periods import triangular

    families = comparisons = controls = 0
    for r in range(1, 8):
        for k in (4*r+5, 7*r+11):
            b = triangular(k)+r
            groups = defaultdict(list)
            for f in contenders(b):
                families += 1
                counts = Counter(f.parts)
                alpha = [t-k+i for i, t in enumerate(sorted(counts, reverse=True))]
                extra = [j for j, m in counts.items() for _ in range(m-1)]
                assert sum(alpha)+sum(extra) == r
                centre = k*k+2*sum(extra)
                assert f.offsets[:r] == tuple(
                    k*k+2*r-i*i+(2*i-1)*alpha[i]-2*sum(alpha[:i]) for i in range(r))
                assert f.offsets[r:k-r+1] == tuple(centre-i*i for i in range(r, k-r+1))
                assert f.offsets[k-r+1:] == tuple(
                    2*k*j-j*j+2*sum(min(j, h) for h in extra) for j in reversed(range(r)))
                groups[centre].append(f)
            for group in groups.values():
                assert len(group) == len({f.offsets for f in group})
                for x in group:
                    xs = set(x.offsets)
                    inside = set(x.offsets[r+1:k-r])
                    for y in group:
                        if x == y:
                            continue
                        comparisons += 1
                        ys = set(y.offsets)
                        lost = xs - ys
                        edges = {x.offsets[j] for i, a in enumerate(x.offsets) if a in lost
                                 for j in (i-1, i, i+1) if 0 <= j <= k}
                        assert len(edges) <= 3*len(lost)
                        for n in (0, 1, k*k+2, 2*b+17):
                            # The product covers the per-prime charge in section 2.
                            if n not in edges:
                                cover = lcm(*x.gaps)*prod(abs(n-z) for z in edges)
                                assert (cover*y.divisor(n)) % x.divisor(n) == 0
                        for a in ys - xs:
                            j = y.offsets.index(a)
                            assert j < r or j > k-r
                            assert all(y.offsets[t] not in inside for t in (j-1, j+1)
                                       if 0 <= t <= k)
                            # Test one usable prime from an interior distance.
                            for q in primes_through(2*b):
                                if q <= 2*r+2 or any((a-z) % q == 0 for z in xs-inside):
                                    continue
                                if any((a-z) % q == 0 for z in inside):
                                    assert prime_part(y.divisor(a), q) >= q*prime_part(x.divisor(a), q)
                                    controls += 1
                                    break
    print(f"Checked {families} shapes, {comparisons} comparisons and {controls} local gains.")


def verify_extension():
    with Path(__file__).with_name("losses-extension.csv").open() as stream:
        survey = list(csv.DictReader(stream))
    assert [int(row['budget']) for row in survey] == list(range(106, 121))
    count = 0
    for row in survey:
        b = int(row['budget'])
        fs = contenders(b)
        assert len(fs) == len({f.numerator for f in fs}) == int(row['candidates'])
        m = joint_period(b, fs)
        assert m == int(row['joint']) == int(row['period']) and row['removed'] == '1'
        saved = dict(tuple(map(int, pair.split('='))) for pair in row['nonzero_witnesses'].split())

        def label(n):
            return min((raw_column(f.parts, n)[1], i) for i, f in enumerate(fs))

        zero = label(0)
        powers = []
        for p in primes_through(2*b):
            if m % p == 0:
                n = saved.pop(p, 0)
                assert 0 <= n < m
                assert (label(n) if n else zero) != label(n+m//p)
                powers.append(prime_part(m, p))
                count += 1
        assert not saved and prod(powers) == m
    print(f"Confirmed all {count} failed shifts for budgets 106 through 120. No reductions.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimisation to enable checks.")
    check_structure()
    verify_extension()
