"""Exact checks of the overlap identities and a finite prime example.

Run with Python 3.10 or later. The signed prime sums printed at the end
use floating-point logarithms. The Lean proofs are independent of them.
"""

from itertools import accumulate
from math import fsum, log

from divisor_periods import primes_through


def mask(q):
    return 3*(q//4 % 2) - 2*(q//5 % 2) - q//3 % 2


def deep(q):
    return mask(q) + mask(q//2) - mask(q//3)


def depth(k, size):
    """Construct the multipliers a and the remaining coefficients b."""
    assert 1 <= k <= size
    a = [0]*(k+1)
    b = [0]*(size+1)
    for r in range(1, k+1):
        a[r] = 1 if r == 1 else -b[r]
        for d in range(r, size+1, r):
            b[d] += a[r] if d//r % 2 else -a[r]
    assert b[1] == 1 and not any(b[2:k+1])
    assert sum(map(abs, a)) <= k*k
    return a, b


def row_weights(k, size):
    """Obtain weights both from interval endpoints and from scaled masks."""
    a, b = depth(k, max(k, size//3))
    prefix = list(accumulate(b))
    weights = [3*prefix[q//4]-2*prefix[q//5]-prefix[q//3] for q in range(size+1)]
    for q, value in enumerate(weights):
        assert value == sum(a[r]*mask(q//r) for r in range(1, k+1))
    assert max(map(abs, weights)) <= 3*k*k
    return weights


def tilted(f, n):
    return 3*f[n//4] - 2*f[n//5] - f[n//3]


def check_identities():
    for function, period in [(mask, 120), (deep, 720)]:
        block = [function(q) for q in range(period)]
        assert block == [function(q+period) for q in range(period)]
        assert sum(block) == 0
        assert all(block != block[h:]+block[:h] for h in range(1, period))
    assert sum(mask(q) == 0 for q in range(120)) == 32
    assert [deep(q) for q in range(3, 15)] == [-1, 2] + [0]*7 + [2]*3
    for k in range(1, 51):
        w = row_weights(k, 1440)
        assert not any(w[5:3*(k+1)])
        if k == 3:
            assert w == list(map(deep, range(1441)))

    # Deliberately irregular integer data, with both signs and f(0) = 0.
    limit = 2048
    f = [0] + [(73*j*j + 3*j) % 157 - 78 for j in range(1, limit+1)]
    alt = [sum(tilted(f, n//d)*(1 if d % 2 else -1) for d in range(1, n+1))
           for n in range(limit+1)]
    for n in range(limit+1):
        tail = sum(deep(n//j)*(f[j]-f[j-1]) for j in range(1, n//12+1))
        assert alt[n] + alt[n//2] - alt[n//3] == tilted(f, n) + tail

    # Check the growing tail against its direct denominator expansion.
    for m in range(2, 201):
        n = m*m
        level = int(log(m))+1
        k = 5*level-1
        _, b = depth(k, max(k, n//3))
        direct = sum(b[d]*tilted(f, n//d) for d in range(k+1, n//3+1))
        weights = row_weights(k, n)
        assert direct == sum(weights[n//j]*(f[j]-f[j-1]) for j in range(1, n//(15*level)+1))


def example(m):
    n = m*m
    level = int(log(m))+1
    k = 5*level-1
    top = n//(15*level)
    w = row_weights(k, m)
    primes = set(primes_through(top))
    count = 0
    logs = []
    baseline = 0
    for j in range(m+1, top+1):
        q = n//j
        assert 15*level <= q < m and q//3-q//5 >= 2*level
        if w[q]:
            count += 1
            baseline += w[q]
            if j in primes:
                logs.append(w[q]*log(j))
    value = fsum(logs) - baseline
    print(f'{m:6} {k:3} {top:9} {max(0,top-m):9} {count:9} {value:12.4f} '
          f'{abs(value)/(m*log(m)**2):10.6f}')


if __name__ == '__main__':
    check_identities()
    print('Exact integer checks passed.')
    print('     m   K       top      rows   nonzero       signed      ratio')
    for root in [100, 256, 1024, 4096, 16384]:
        example(root)
