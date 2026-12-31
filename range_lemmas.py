"""Finite tests of the gap and omission arguments in RANGE.md."""

from collections import defaultdict
from math import lcm

from divisor_periods import prime_part, primes_through
from periods import contenders, triangular


def power(n, q):
    x = prime_part(n, q)
    result = 0
    while x > 1:
        result += 1
        x //= q
    return result


def sample(k, r):
    groups = defaultdict(list)
    for f in contenders(triangular(k)+r):
        groups[sum(f.parts)-sum(set(f.parts))].append(f)
        distinct = len(set(f.gaps)-{1})
        assert distinct*(distinct+1)*(distinct+2) <= 6*r
    tested = skipped = extra = 0
    for v, fs in groups.items():
        centre = k*k+2*v
        interior = {centre-i*i for i in range(r+1, k-r)}
        for x in fs:
            xs = set(x.offsets)
            assert interior <= xs
            for y in fs:
                if y == x:
                    continue
                tested += 1
                ys = set(y.offsets)
                diff = [i for i in range(k+1) if x.offsets[i] != y.offsets[i]]
                top = [i for i in diff if i < r]
                bottom = [i for i in diff if i > k-r]
                assert len(diff) == len(top)+len(bottom)
                if bottom:
                    i = min(bottom)
                    assert y.offsets[i] not in xs
                    step = y.offsets[i-1]-y.offsets[i]
                    assert step in range(2*i-1, 2*i+2*(r//(k-i+1)), 2)
                if top:
                    i = max(top)
                    assert x.offsets[i+1] == y.offsets[i+1]
                    assert y.offsets[i]-y.offsets[i+1] == (2*i+1)*y.gaps[i]
                    if y.offsets[i] in xs:
                        j = x.offsets.index(y.offsets[i])
                        assert j < i
                        skipped += 1
                        deficit = sum(2*(i-t)*x.gaps[t] for t in range(j, i+1))
                        assert deficit >= 2*i+1 and deficit % (2*i+1) == 0
                missing = xs-ys
                neighbours = {x.offsets[j] for i, a in enumerate(x.offsets) if a in missing
                              for j in (i-1, i, i+1) if 0 <= j <= k}
                # The initial comparison can charge at most these target entries.
                for n in (2*triangular(k)+2*r+1, k*k+2*r+1):
                    cap = lcm(*x.gaps)
                    for z in neighbours:
                        cap *= n-z
                    assert (cap*y.divisor(n)) % x.divisor(n) == 0
                extra += len(ys-xs)

    # All allowed square residues for each prime. Count hits with multiplicity
    # in the list, even when two offsets coincide modulo the prime.
    hits = gains = 0
    for q in primes_through(k//2):
        if q == 2:
            continue
        squares = {j*j % q for j in range(1, q)}
        for v, fs in groups.items():
            c = k*k+2*v
            for sq in squares:
                n = (c-sq) % q
                if not any((n-c+i*i) % q == 0 for i in range(r+1, k-r)):
                    continue
                info = [(power(f.divisor(n), q),
                         sum((a-n) % q == 0 for i, a in enumerate(f.offsets)
                             if i <= r or i >= k-r)) for f in fs]
                clean = {val for val, h in info if not h}
                if not clean:
                    continue
                assert len(clean) == 1
                base, = clean
                for val, h in info:
                    assert 2*(val-base) >= h
                    gains += bool(h)
                    hits += h
    return tested, skipped, extra, gains, hits


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimisation to enable checks.")
    results = [sample(48, r) for r in range(1, 9)]
    pairs, jumps, extra, gains, hits = map(sum, zip(*results))
    print(f"Checked {pairs:,} ordered pairs, {jumps} skipped matches and {extra:,} new offsets.")
    print(f"Checked {gains:,} positive comparisons with {hits:,} extra hits.")
