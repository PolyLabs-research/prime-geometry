"""Cross-check the staircase correction and print the small error ratios.

All identities below use integer arithmetic. Ratios for the plot use
floating point and play no role in the Lean proofs.
"""

from math import lcm, log, prod, sqrt

from divisor_periods import primes_through
from periods import staircase_fast, staircase_period


def missing_primes(k, primes):
    """Return the predicted correction indexed by depth t = floor(log_p k)."""
    missing = {}
    for p in primes:
        if p > 2*k:
            break
        power, depth = 1, 0
        while power*p <= k:
            power *= p
            depth += 1
        if p == 2*k-1 or (depth and p*power <= 2*k < (p+1)*power):
            assert depth not in missing
            missing[depth] = p
    return missing


def ratio(k):
    return abs(log(staircase_period(k)) - 3*k) / (sqrt(k)*log(k)**2)


def verify(limit=500):
    primes = list(primes_through(2*limit))
    ordinary = [1]
    for n in range(1, 2*limit+1):
        ordinary.append(lcm(ordinary[-1], n))
    r = 1
    for k in range(2, limit+1):
        for j in range(k-1):
            r = lcm(r, k*k-j*j)
        assert r == staircase_fast(k)
        if k < 74:
            assert r == staircase_period(k)
        loss = missing_primes(k, primes)
        assert r * prod(loss.values()) == ordinary[k] * ordinary[2*k]
        assert len(loss) <= k.bit_length()
        if k >= 3:
            assert all((r % p == 0) == (p <= 2*k-3) for p in primes)
    print(f"Exact LCM, prime support and correction checks passed through height {limit}.")


if __name__ == "__main__":
    verify()
    print("height   staircase LCM   normalized error")
    for k in range(4, 11):
        print(f"{k:>6}   {staircase_period(k):>13,}   {ratio(k):.9f}")
