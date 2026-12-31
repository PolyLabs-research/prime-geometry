"""Shortest periods for the divisors of individual partitions. See LOSSES.md.

Only split residue classes containing offsets. An empty child of such a
class has the same divisor part as every other empty child of that class.
"""

from math import gcd, lcm, prod


def primes_through(n):
    sieve = bytearray([1]) * (n+1)
    for p in range(2, n+1):
        if sieve[p]:
            yield p
            for j in range(p*p, n+1, p):
                sieve[j] = 0


def prime_part(n, p):
    """Largest power of p dividing a positive integer."""
    if n <= 0 or p < 2:
        raise ValueError("Expected n > 0 and p >= 2")
    t = 1
    while n % p == 0:
        n //= p
        t *= p
    return t


def component(f, p, cap, height, peaks, materialize=False):
    """Return the least local period, or the actual block if requested.

    height is the p-part of the lcm of all divisor values. cap is a
    known power of p giving a period. peaks stores (offset, d(offset)).
    """
    cap = min(cap, height)
    if height == 1:
        return (1,) if materialize else 1
    cells = [] if materialize else None

    def leaf(r, m, d):
        if materialize and d > 1:
            cells.append((r, m, d))
        return 1, d

    def walk(r, m, points):
        # All widths here are congruent to r modulo m. An offset in
        # this node bounds the value at a width closest to that offset.
        top = max(d for _, d in points)
        if m == cap or top == 1:
            return leaf(r, m, top)
        step = m*p
        groups = {}
        for c, d in points:
            groups.setdefault(c % step, []).append((c, d))
        size = 1
        value = None
        if len(groups) < p:
            empty = next(x for x in range(r, step, m) if x not in groups)
            value = 1 if m == 1 else gcd(f.divisor(empty), height)
            # In an empty child every offset valuation is minimal on
            # the parent. Equality with the upper bound settles it.
            if value == top:
                return leaf(r, m, value)
            if materialize and value > 1:
                for x in range(r, step, m):
                    if x not in groups:
                        leaf(x, step, value)
        for x, group in groups.items():
            child_size, sample = walk(x, step, group)
            size = max(size, child_size)
            if value is not None and sample != value:
                size = max(size, step)
            value = sample
        return size, value

    size, _ = walk(0, 1, [(c, gcd(d, height)) for c, d in peaks])
    if not materialize:
        return size
    block = [1]*size
    for r, step, value in cells:
        for j in range(r, size, step):
            block[j] = value
    return tuple(block)


def components(b, families, materialize=False):
    """For each relevant prime give one period or block per candidate."""
    peaks = [[(c, f.divisor(c)) for c in f.offsets] for f in families]
    maxima = [lcm(*(d for _, d in group)) for group in peaks]
    joint = lcm(*maxima)
    for p in primes_through(2*b):
        if joint % p:
            continue
        power = p
        while power*p <= 2*b:
            power *= p
        yield p, [component(f, p, power*power, prime_part(m, p), group, materialize)
                  for f, m, group in zip(families, maxima, peaks)]


def joint_period(b, families):
    """Shortest repeat of every divisor together, before taking the winner."""
    return prod(max(sizes) for p, sizes in components(b, families))
