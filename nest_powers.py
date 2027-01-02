"""Enclose the higher prime powers in ψ(n) − θ(n), in integer billionths.

Run this file directly for an independent exhaustive check through n = 1,024.
"""

from math import isqrt

_UNIT = 1 << 80
_SCALE = 10**9
_TERMS = 27
_SLACK = 116


def _lower(a, b):
    """Round down 2 atanh(a/b) in units of 2⁻⁸⁰ for 0 ≤ a/b ≤ 1/3."""
    # Each truncated power loses at most 1 + 1/9 + ... = 9/8 units.
    # Division by each odd index loses less than one additional unit.
    # After index 53 the tail is at most 2*UNIT*9/(8*55*3**55) < 1.
    # Hence the total shortfall is below 2*27*(9/8+1)+1 < SLACK.
    power = _UNIT*a//b
    aa, bb = a*a, b*b
    total = 0
    for j in range(1, 2*_TERMS, 2):
        total += power//j
        power = power*aa//bb
    return 2*total


def higher_powers(ns):
    """Map each integer 0 ≤ n < 2³⁹ to outward bounds on 10⁹(ψ(n) − θ(n))."""
    points = sorted(set(ns))
    if not points:
        return {}
    if any(not isinstance(n, int) or not 0 <= n < 1 << 39 for n in points):
        raise ValueError('Expected integer arguments in [0, 2**39).')
    # Each p contributes log p once at each of p², p³, ... up to the limit.
    top = points[-1]
    root = isqrt(top)
    composite = bytearray(root+1)
    events = []
    log_two = _lower(1, 3)
    for p in range(2, root+1):
        if composite[p]:
            continue
        for multiple in range(p*p, root+1, p):
            composite[multiple] = 1
        # log p = k log 2 + 2 atanh((p−2ᵏ)/(p+2ᵏ)).
        k = p.bit_length()-1
        base = 1 << k
        lower = k*log_two + _lower(p-base, p+base)
        power = p*p
        while power <= top:
            events.append((power, lower, (k+1)*_SLACK))
            power *= p
    events.sort()
    bounds = {}
    i = total = error = 0
    for n in points:
        while i < len(events) and events[i][0] <= n:
            _, value, slack = events[i]
            total += value
            error += slack
            i += 1
        bounds[n] = (total*_SCALE//_UNIT, -((-(total+error)*_SCALE)//_UNIT))
    return bounds


def _check():
    from fractions import Fraction
    from math import lcm

    assert 2*_UNIT*9 < 8*55*3**55
    assert 2*_TERMS*(Fraction(9, 8)+1)+1 < _SLACK

    # Independent rational enclosure using exact powers with a geometric tail.
    def series(z):
        partial = 2*sum(z**j/j for j in range(1, 40, 2))
        return partial, partial + 2*z**41/(41*(1-z*z))

    # ψ(n) − θ(n) is the log of lcm(1,...,n) divided by the primorial.
    # Use trial division to identify primes and check every prefix.
    two = series(Fraction(1, 3))
    bounds = higher_powers(reversed(range(1025)))
    assert len(bounds) == 1025 and higher_powers([]) == {}
    common = primorial = 1
    previous = None
    for n in range(1025):
        if n >= 2:
            common = lcm(common, n)
            if all(n % d for d in range(2, isqrt(n)+1)):
                primorial *= n
        ratio, rem = divmod(common, primorial)
        assert rem == 0
        if ratio != previous:
            k = ratio.bit_length()-1
            tail = series(Fraction(ratio-(1 << k), ratio+(1 << k)))
            left, right = (_SCALE*(k*x+y) for x, y in zip(two, tail))
            previous = ratio
        lo, hi = bounds[n]
        assert lo <= left <= right <= hi and hi-lo <= 1, n
    print('Higher prime powers verified at every n from 0 to 1,024.')


if __name__ == '__main__':
    _check()
