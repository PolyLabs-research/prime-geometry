"""Explore cancellation between staircase rows and neighbouring quotient bands.

The Lean proofs use integer and real inequalities. This is a separate numerical
experiment. Integer intervals certify the finite comparison of absolute
sums. Floating-point calculations supply the printed approximations.
"""

from array import array
from fractions import Fraction
from math import fsum, isclose, log

from divisor_periods import primes_through
from periods import staircase_fast, staircase_period


def events(limit):
    """Heights at which each prime enters the LCM with one more copy."""
    if limit < 2:
        raise ValueError("Use a height of at least two.")
    for p in primes_through(max(2, 2*limit-3)):
        # First occurrence. The second factor of two also arrives at height two.
        yield p, 2 if p == 2 else (p+3)//2
        power = p
        while power <= limit:
            yield p, power                    # exponent 2t
            odd_height = (p+1)*power//2
            if odd_height <= limit:
                yield p, odd_height           # exponent 2t+1
            power *= p


def errors(limit):
    """Use compensated summation for display values of the staircase error."""
    rows = array("d", [0.0]) * (limit+1)
    for p, j in events(limit):
        rows[j] += log(p)
    total = carry = 0.0
    for j, x in enumerate(rows):
        adjusted = (x-3 if j else 0.0) - carry
        new = total + adjusted
        carry = (new-total) - adjusted
        total = new
        rows[j] = total
    return rows


def alt(e, n):
    """Group equal integer quotients before alternating their signs."""
    start = 1
    terms = []
    while start <= n:
        q = n//start
        end = n//q
        if (end-start) % 2 == 0:
            terms.append(e[q] if start % 2 else -e[q])
        start = end+1
    return fsum(terms)


def pair(e, n, r):
    return 2*e[n//(4*r)] - e[n//(4*r-1)] - e[n//(4*r+1)]


def check(e):
    for k in range(2, 121):
        r = staircase_period(k)
        assert r == staircase_fast(k)
        assert isclose(e[k], log(r) - 3*k, abs_tol=1e-10)
    for k in [144, 169, 256, 529, 1024, 4096]:
        assert isclose(e[k], log(staircase_fast(k)) - 3*k, abs_tol=1e-10)
    for n in range(1, 513):
        increments = [0.0] + [e[j] - e[j-1] for j in range(1, n+1)]
        odd = fsum(increments[j] for j in range(1, n+1) if (n//j) % 2)
        paired = fsum(increments[j] * (1, 0, 0, -1)[(n//j) % 4] for j in range(1, n+1))
        assert isclose(odd, alt(e, n), abs_tol=1e-10)
        assert isclose(paired, fsum(pair(e, n, r) for r in range(1, n+1)), abs_tol=1e-10)
        assert isclose(e[n], odd + alt(e, n//2) + paired, abs_tol=1e-10)


def scan(limit=2048):
    """The signed and absolute sums are both for the first floor(m/4) pairs."""
    if limit < 64:
        raise ValueError("Use a square index of at least 64 for the cross-checks.")
    e = errors(limit**2)
    check(e)
    print(" m       n    pairs     signed     absolute   |signed|/abs   abs/(m log²m)  moment/(m² log³m)")
    ratios = []
    for m in range(4, limit+1):
        n = m*m
        values = [pair(e, n, r) for r in range(1, m//4+1)]
        signed, mass = fsum(values), fsum(map(abs, values))
        moment = fsum(r*x*x for r, x in enumerate(values, 1))
        residual = e[n] - alt(e, n) - alt(e, n//2)
        assert abs(residual-signed) <= 21*m + 1e-8
        ratios.append((mass/(m*log(m)**2), m))
        if m & (m-1) == 0 or m in (12, limit):
            share = abs(signed)/mass if mass else 0
            print(f"{m:4} {n:8} {len(values):6} {signed:11.3f} {mass:12.3f}"
                  f" {share:12.2%} {ratios[-1][0]:13.6f} {moment/(m*m*log(m)**3):16.6f}")
    print("Largest absolute sum / weight and its index", max(ratios))
    for low in (8, 64, 256, 1024):
        if low <= limit:
            print(f"Maximum for {low} ≤ m ≤ {limit}", max(x for x in ratios if x[1] >= low))
    print("Changes for m = 8 to 11", [round(e[(m+1)**2] - e[m*m], 6) for m in range(8, 12)])
    print("Combined excess", e[144] - e[64])


POWER = 256
SCALE = POWER * 10**6


def log_interval(x):
    """Enclose SCALE * ln x, using 0.693147 < ln 2 < 0.693148."""
    b = (x**POWER).bit_length() - 1
    return 693147 * b, 693148 * (b+1)


def interval_scan(limit=2048):
    """Compute rational bounds on sum |pair| / (m log² m) for every m."""
    lo, hi = (array("q", [0]) * (limit**2 + 1) for _ in range(2))
    for p, j in events(limit**2):
        lower, upper = log_interval(p)
        lo[j] += lower
        hi[j] += upper
    for j in range(1, len(lo)):
        lo[j] += lo[j-1] - 3*SCALE
        hi[j] += hi[j-1] - 3*SCALE
    ratios, moments = {}, {}
    for m in range(4, limit+1):
        n = m*m
        lower_mass = upper_mass = upper_moment = 0
        for r in range(1, m//4+1):
            a, b, c = (n//d for d in (4*r+1, 4*r, 4*r-1))
            # Each prefix is formed from the same rowwise lower or upper
            # bounds, so subtracting like prefixes removes common rows exactly.
            low = (lo[b]-lo[a]) - (hi[c]-hi[b])
            high = (hi[b]-hi[a]) - (lo[c]-lo[b])
            assert low <= high
            lower_mass += max(low, -high, 0)
            upper_mass += max(high, -low)
            upper_moment += r * max(high, -low)**2
        l, h = log_interval(m)
        ratios[m] = (Fraction(lower_mass*SCALE, m*h*h), Fraction(upper_mass*SCALE, m*l*l))
        moments[m] = Fraction(upper_moment*SCALE, m*m*l**3)
    return ratios, moments


def certify():
    bounds, moments = interval_scan()
    lo, hi = bounds[16]
    other, idx = max((b, m) for m, (_, b) in bounds.items() if m != 16)
    print("Rational enclosure at m=16 (displayed as decimals)", float(lo), float(hi))
    print("Largest upper bound away from m=16", float(other), "at", idx)
    assert other < lo and hi < Fraction(252, 1000)
    m = max(moments, key=moments.get)
    assert moments[m] < Fraction(1, 10)
    print("Largest weighted second moment upper ratio", float(moments[m]), "at", m)
    print("Finite interval check passed through m=2048.")


if __name__ == "__main__":
    scan()
    certify()
