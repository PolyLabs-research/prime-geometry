"""Cross-check the eventual return law against independent walk calculations."""

from collections import Counter
from math import factorial, gcd, prod

from growth import candidates, family_max, longest
from partitions import partitions
from quasi import Family, analyse, shortest


def product_divisor(f, n):
    """The adjacent omission expression in QUASI.md, including formal offsets."""
    widths = [n-c for c in f.offsets]
    terms = [q*prod(widths[:i] + widths[i+2:]) for i, q in enumerate(f.gaps)]
    return gcd(prod(widths[1:]), *terms)


def check_families():
    total = 0
    for b in range(1, 16):
        for p in partitions(b, b):
            f = Family.build(p)
            assert len(f.numerator) == len(set(p))+1 and f.numerator[-1] == 1
            m = f.modulus()
            for n in range(2*b + 20):
                d = f.divisor(n)
                assert d == product_divisor(f, n) and m % d == 0
                assert f.divisor(n+m) == d
                if n > f.offsets[0]:
                    assert f.period(n) == family_max(n, p)
                assert f.period(n+2*b+m) == family_max(n+2*b+m, p)
            total += 1
    for k in range(1, 21):
        f = Family.build(tuple(range(k, 0, -1)))
        assert f.offsets == tuple(k*k-i*i for i in range(k+1))
        assert f.modulus() == f.divisor(0) == k*factorial(2*k-2)
    print(f"Checked the recurrence, divisors and periods for {total:,} partitions.")


def seven(law):
    assert Counter(i for i, _ in law.branches) == {0: 1158, 1: 1042}
    assert law.branches[44] == (0, 8) and law.branches[1144] == (0, 16)
    for n in range(21, 2221):
        a = gcd(n*gcd(n, 10), 2*n+80)
        b = gcd(n+1, 4)*gcd(n, 110)
        assert a != b
        assert law.branches[n % 2200] == (int(a > b), min(a, b))
        periods = dict(candidates(n, 7))
        assert periods[4,2,1] * a == n**3-9*n*n+2*n+80
        assert periods[3,2,1,1] * b == n**3-14*n*n+31*n+110
        assert law.value(n) == max(periods.values())
        assert list(periods.values()).count(law.value(n)) == 1


# Budget, partition period, curve period, curve count, final exceptional width
EXPECTED = [(1,1,1,1,None), (2,2,2,2,None), (3,1,4,3,None), (4,30,30,6,None),
            (5,504,504,8,None), (6,1,72,9,72), (7,1100,2200,14,20),
            (8,360360,360360,29,16), (10,1,720,36,1440), (15,1,25200,90,93625)]


def check_laws():
    for b, choices, period, curves, last in EXPECTED:
        law = analyse(b)
        assert len(shortest([i for i, d in law.branches])) == choices
        assert len(law.branches) == period and len(set(law.branches)) == curves
        assert (law.exceptions[-1][0] if law.exceptions else None) == last
        for n in [2*b, law.cutoff, law.cutoff+period, 10**20+7, 10**20+44]:
            assert (longest(n, b) != law.value(n)) == any(e[0] == n for e in law.exceptions)
        if last is not None:
            assert law.value(last) < longest(last, b)
            assert law.value(last+1) == longest(last+1, b)
        if b == 7:
            seven(law)
        print(f"{b:2} twos  {period:7,} widths  {curves:2} curves  last exception {last}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimisation to enable checks.")
    check_families()
    check_laws()
