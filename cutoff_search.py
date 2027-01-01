"""Certify survival of the excess powers, or flag a possible loss. See CUTOFF.md.

Search distances and counts, never partitions. A failure is inconclusive.
The two actual losses have separate proofs and direct gcd witnesses.
"""
from argparse import ArgumentParser
from math import isqrt

from divisor_periods import primes_through
from half_checks import exponent, valuation
from square_core import longest_run


def balance(total, count):
    assert count > 0 or total == 0
    return [(total+i)//count for i in range(count)]


def ceil_root(n):
    return isqrt(n-1)+1 if n > 0 else 0


def distances(k, r, p, F, target):
    """Necessary locations, choosing the endpoint b of larger valuation."""
    power = p
    while power*p < 4*k:
        power *= p
    while power > 1:
        s = valuation(power, p)
        depth = max((target+1)//2, target-s)
        if depth <= F:
            for c in range(power, 4*k, 2*power):
                if c % (p*power):
                    yield from locations(k, r, c, p**depth, s)
        power //= p


def locations(k, r, c, step, s):
    """Invert the two square inequalities by integer square roots."""
    J = c//2
    for t in range(max(0, J+1-k), k+1):
        j = J-t
        left = r-t*(k-j)
        # j=0 can only contribute with one repeat of k, already a full arc.
        if j < 1 or left < 0:
            break
        for b in (j, j+1):
            top = b*b+2*t*(b-j)
            for D in range(step, top+2*left+1, step):
                q = top-D
                for i in range(ceil_root(q), min(j-1, isqrt(q+2*left))+1):
                    yield i, j, b, t, i*i-q, D, s
            bottom = (b+t)**2
            for D in range(step, (k+t)**2-bottom+2*left+1, step):
                q = bottom+D
                for i in range(max(j+2, ceil_root(q-2*left)-t), min(k, isqrt(q)-t)+1):
                    yield i, j, b, t, q-(i+t)**2, D, s


def shapes(k, r, p, target, i, j, b, t, C, D, s):
    """For every possible source give a shape costing at most as much.

    It is fine to overestimate what is possible. If no retained replacement
    is validated for a shape, its cost remains a possible obstruction.
    """
    M = valuation(D, p)
    allowance = M+min(M, s)-target
    z = k-j
    left = r-z*t
    if C > 2*left:
        return
    if i < j:
        for n in range(C % 2, left//(i+1)+1, 2):
            total = (C+n)//2
            if total > left or total < n*(i+1):
                break
            if n:
                # Any contributing raise precludes a repeat reaching i.
                if max(valuation(2*i-1, p), valuation(2*i+1, p)) > allowance:
                    continue
                low = max(0, total-n*(j if t else b))
                high = min(t*(j-i), total-n*(i+1))
                if low <= high:
                    for w in sorted({low, high}):
                        yield balance(total-w, n), balance(z*t+w, t)
            else:
                # full repeats reach i, extra of these also reach i-1.
                q = j-i
                for full in range(max(0, total-t*(q-1)), min(t, total//q)+1):
                    if valuation(2*(i+full)+1, p) > allowance:
                        continue
                    for extra in range(min(full, left-total if i else 0)+1):
                        if i and valuation(2*(i+extra)-1, p) > allowance:
                            continue
                        smaller = balance(z*(t-full)+total-full*q, t-full)
                        yield [], [z+q+1]*extra+[z+q]*(full-extra)+smaller
                        break  # a cheapest choice suffices
    else:
        y = k-i
        for n in range(C % 2, (0 if t else left//(b+1))+1, 2):
            total = (C+n)//2
            if total > left or total < n*(b+1):
                break
            for m in range(total-n*(b+1)+1):
                low = max(m, total-n*i)
                high = min(m*(i-j-1), total-n*(b+1))
                if low > high or valuation(2*(i+m+t)-1, p) > allowance:
                    continue
                # A repeat of size y may be necessary to change step i.
                extra = int(y > 0 and valuation(2*(i+m+t)+1, p) > allowance)
                if y*(m+extra)+total > left:
                    continue
                for w in sorted({low, high}):
                    yield balance(total-w, n), [z]*t+balance(m*y+w, m)+[y]*extra


def audit_shape(k, p, F, target, i, h, v):
    """Rebuild from the gaps. Test the period by evaluating the gcd exponent."""
    g = [1]*k
    copies = [0]*k
    for a in h:
        g[a-1] += 1
    for d in v:
        copies[k-d] += 1
    x = [0]*(k+1)
    count = len(v)
    for j in reversed(range(k)):
        x[j] = x[j+1]+g[j]*(2*(j+count)+1)
        count -= copies[j]
    assert len(longest_run(x)) >= (k+1)//2
    value = exponent(x, g, x[i], p)
    assert any(exponent(x, g, x[i]+u*p**(target-1), p) != value
               for u in range(1, p)), (k, p, F, target, i, h, v)


def witness(k, r, p, F, target, i, j, h, v, audit):
    """Check a triple for every surplus from its cost through r."""
    spare = r-sum(h)-sum(v)
    assert spare >= 0 and j > 0 and i not in (j, j+1)
    assert all(a > 0 for a in h+v)

    def offset(z):
        return (k*k-z*z+sum(2*a-1 for a in h if a > z)
                + 2*sum(min(d, k-z) for d in v))

    def mult(z):
        return 2*z+1+2*sum(d >= k-z for d in v)

    A = max(valuation(mult(z), p) for z in (i-1, i) if 0 <= z < k)
    x = offset(i)
    score = (valuation(x-offset(j), p)+valuation(x-offset(j+1), p)
             - valuation(1+h.count(j+1), p)-A)
    if score < target:
        return False
    P = p**F
    if score == F+1 and (p-1)*P <= k*k+2*r:
        # Count both boundary positions pessimistically. All interior
        # differences are unchanged by either kind of unit filler.
        hits = sum((x-offset(z)) % P == 0 for z in range(1, k))
        if hits+2 >= p:
            return False
    fills = [(0, 0)] if not spare else []
    if spare and i:
        fills.append((spare, 0))
    if spare and i < k-1 and j < k-1:
        fills.append((0, spare))
    for raises, repeats in fills:
        # Largest and next distinct costs, with zero as padding.
        a = sorted(set(h+[int(raises > 0), 0]), reverse=True)+[0]
        d = sorted(set(v+[int(repeats > 0), 0]), reverse=True)+[0]
        if max(k+1-a[0]-d[0], a[0]-a[1], d[0]-d[1]+1) < (k+1)//2:
            continue
        if audit:
            for extra in range(spare+1):
                audit_shape(k, p, F, target, i, h+[1]*min(raises, extra),
                            v+[1]*min(repeats, extra))
        return True
    return False


def interval(k, p, low, high, F, audit=False):
    """Return None on success. An unresolved score is only an upper bound."""
    r = high
    for target in reversed(range(F+1, 2*F+1)):
        unresolved = k+1
        for data in distances(k, r, p, F, target):
            i, j, b, t, C, D, s = data
            for h, v in shapes(k, r, p, target, *data):
                cost = sum(h)+sum(v)
                if cost > r:
                    continue
                if i == 0 and j == k-1 and t:
                    # Every cost contributes, so this case has no slack.
                    if cost < low or witness(k, cost, p, F, target, i, j, h, v, audit):
                        continue
                if witness(k, r, p, F, target, i, j, h, v, audit):
                    r = cost-1
                    if r < low:
                        return None
                else:
                    unresolved = min(unresolved, cost)
        if unresolved <= r:
            return target, max(unresolved, low), r
    return None


def check_range(k, start, stop, audit=False):
    """Group consecutive surpluses having the same F for each prime."""
    flags = {}
    for p in primes_through(k):
        if p == 2:
            continue
        low = start
        F = 0
        while p**(F+1) <= k*k+2*low:
            F += 1
        while low <= stop:
            high = min(stop, (p**(F+1)-1-k*k)//2)
            result = interval(k, p, low, high, F, audit)
            if result:
                flags.setdefault(p, []).append(result)
            low = high+1
            F += 1
    return flags


def cross_check():
    """Every excess triple from actual small partitions must pass the filters."""
    from periods import contenders, triangular
    checked = 0
    for k in range(3, 14):
        for r in range(k+1):
            families = contenders(triangular(k)+r)
            for p in primes_through(k):
                if p == 2:
                    continue
                F = 0
                while p**(F+1) <= k*k+2*r:
                    F += 1
                possible = {T: set(distances(k, r, p, F, T)) for T in range(F+1, 2*F+1)}
                for f in families:
                    x = f.offsets
                    c = [(x[j]-x[j+1])//g for j, g in enumerate(f.gaps)]
                    for j in range(1, k):
                        if c[j] % p:
                            continue
                        t = c[j]//2-j
                        for i in range(k+1):
                            if i in (j, j+1):
                                continue
                            A = max(valuation(c[z], p) for z in (i-1, i) if 0 <= z < k)
                            m, n = (valuation(x[i]-x[z], p) for z in (j, j+1))
                            T = m+n-valuation(f.gaps[j], p)-A
                            if T <= F:
                                continue
                            b = j if m >= n else j+1
                            D = abs(x[i]-x[b])
                            base = b*b-i*i+2*t*(b-j) if i < j else (i+t)**2-(b+t)**2
                            data = (i, j, b, t, D-base, D, valuation(c[j], p))
                            assert data in possible[T], (k, r, p, data)
                            assert any(sum(h)+sum(v) <= r for h, v in shapes(k, r, p, T, *data))
                            checked += 1
    print(f'Checked {checked:,} excess triples from partitions through height 13.')


def survey(audit=False):
    for k in range(37, 298):
        stop = k if k < 297 else 150
        flags = check_range(k, k+2-(k+1)//2, stop, audit)
        assert not flags, (k, flags)
    print('No uncovered excess from budget 703 through 44,403.')
    for k, r, expected in [(297, 151, {3: [(15, 151, 151)]}), (765, 450, {5: [(12, 450, 450)]})]:
        flags = check_range(k, r, r, audit)
        assert flags == expected, (k, flags)
        print(f'At {k*(k+1)//2+r:,} all primes except {next(iter(flags))} are covered.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--audit', action='store_true', help='rebuild every retained witness at every surplus')
    args = parser.parse_args()
    cross_check()
    survey(args.audit)
