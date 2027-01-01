"""Rebuild a high-scoring triple with at most four different cost types.

The score is preserved or improved for any odd prime when j > 0.
FOUR.md handles the possible need to rebuild again when all lifts
are occupied. This file implements the initial score transfer.
"""

from sparse import Shape, order


def balance(total, count):
    """Split a sum into count entries using at most two consecutive values."""
    if not count:
        assert total == 0
        return []
    q, r = divmod(total, count)
    return [q]*(count-r)+[q+1]*r


def transfer(f, i, j, p):
    """Return (candidate, remote index, step index) for an odd prime p."""
    k = f.k
    if p <= 2 or not (0 <= i <= k and 0 <= j < k) or i in (j, j+1):
        raise ValueError('Expected an odd prime and a point away from the step')
    if j == 0:
        # Only one repeat of k can make c_0 divisible by an odd prime.
        if f.v == (k,):
            return f, i, j
        raise ValueError('Step zero without a repeat of k cannot give excess')
    y, z = k-i, k-j
    t = sum(d >= z for d in f.v)
    A = f.penalty(i, p)
    new_i, new_j = i, j
    if i < j:
        active = [a for a in f.h if i < a <= j]
        if not t:
            # Keep the size gap separately.
            h = balance(sum(active), len(active))+[j+1]*f.h.count(j+1)
            v = []
        elif active:
            # No repeat can reach i. Move the excess into the raises.
            W = sum(d-z for d in f.v if d >= z)
            h = balance(sum(active)+W, len(active))
            v = [z]*t
        else:
            # Hold the number reaching i fixed. At most one needs to
            # extend past i, and it can take all otherwise unused cost.
            h = []
            full = sum(d >= y for d in f.v)
            smaller = [d for d in f.v if z <= d < y]
            v = balance(sum(smaller), len(smaller))+[y]*full
            if i and order(2*i-1, p) > A:
                spare = f.r-sum(v)
                assert full and spare > 0
                v[-1] += spare
    else:
        mid = [d-y for d in f.v if y < d < z]
        m, W = len(mid), sum(mid)
        if t:
            # Moving both indices keeps j+t, i+t and the transient
            # increments. Either all t disappear or i moves to k.
            u = min(t, y)
            new_i, new_j = i+u, j+u
            h = []
            v = [z-u]*(t-u)+[y-u+w for w in balance(W, m)]
            if y > u and order(2*(i+t+m)+1, p) > A:
                v.append(y-u)
        elif not m and y not in f.v:
            active = [a for a in f.h if j+1 < a <= i]
            h = balance(sum(active), len(active))+[j+1]*f.h.count(j+1)
            v = []
        else:
            # Only the distance to the more divisible endpoint needs
            # to be exact, provided the gap penalty does not increase.
            b = max((j, j+1), key=lambda b: order(f.x[b]-f.x[i], p))
            active = [a for a in f.h if b < a <= i]
            n = len(active)
            if not n:
                h = []
                v = [y+w for w in balance(W, m)]+[y]*f.v.count(y)
            else:
                # At most one repeat is needed to protect the point.
                w = int(order(2*i-1, p) > A)
                v = [y+w] if w or (y and order(2*i+1, p) > A) else []
                count = 1 if n % 2 else 2
                total = sum(active)+W-(n-count)//2
                h = balance(total-w, count)

    spare = f.r-sum(h)-sum(v)
    assert spare >= 0
    if new_i:
        h += [1]*spare
    else:
        assert z > 1 or not spare
        v += [1]*spare
    g = Shape(k, tuple(h), tuple(v))
    assert g.r == f.r and g.types <= 4
    assert g.steps[1][new_j] == f.steps[1][j] and g.penalty(new_i, p) <= A
    assert g.score(new_i, new_j, p) >= f.score(i, j, p)
    return g, new_i, new_j


def compare_children(g, a, p, P):
    """Check every child in the class of x[a] modulo P.

    Since pP exceeds the entire span, a child contains at most one
    offset. Its value at the offset is the peak. The value one more
    digit away tests the initial gain in the same child.
    """
    values = set()
    hits = {x % (p*P): x for x in g.x}
    for child in range(g.x[a] % P, p*P, P):
        values.add(g.at(child, p))
        if child in hits:
            values.add(g.at(child+p*P, p))
    return len(values) > 1


def check_one(f, i, j, p, counts):
    F, P = f.depth(p)
    score = f.score(i, j, p)
    g, a, b = transfer(f, i, j, p)
    counts['checked'] += 1
    if score <= F:
        return
    counts['excess'] += 1
    counts['four types'] += g.types == 4
    counts['moved'] += a != i
    if score >= F+2:
        counts['deep'] += 1
        assert g.at(g.x[a], p) != g.at(g.x[a]+p**(score-1), p)
    elif not compare_children(g, a, p, P):
        counts['cancelled'] += 1


def replay(max_k=13):
    """All triples congruent modulo an odd prime, including primes above k."""
    from collections import Counter
    from divisor_periods import primes_through
    from periods import contenders, triangular
    from sparse_checks import original
    counts = Counter()
    for k in range(3, max_k+1):
        for r in range(k+1):
            for family in contenders(triangular(k)+r):
                f = original(family)
                for j, c in enumerate(f.steps[1]):
                    for p in primes_through(c):
                        if c % p:
                            continue
                        for i, x in enumerate(f.x):
                            if i not in (j, j+1) and (x-f.x[j]) % p == 0:
                                check_one(f, i, j, p, counts)
    return counts


def random_checks(trials=150):
    """Stress arbitrary positions and seek rare high scores at larger heights."""
    from collections import Counter
    from random import Random
    rng = Random(7612)
    counts = Counter()
    for k in (20, 40, 76, 150, 297, 500, 765, 1024):
        for _ in range(trials):
            h, v, left = [], [], rng.randrange(k+1)
            while left:
                z = rng.randint(1, min(left, k//rng.choice((1, 2, 8, 50))+1))
                left -= z
                rng.choice((h, v)).append(z)
            f = Shape(k, tuple(h), tuple(v))
            for _ in range(6):
                i = rng.randrange(k+1)
                j = rng.choice([j for j in range(1, k) if i not in (j, j+1)])
                transfer(f, i, j, rng.choice((3, 5, 7, 11, 13, 17)))
                counts['arbitrary'] += 1
            for p in (3, 5, 7):
                F, _ = f.depth(p)
                for j, c in enumerate(f.steps[1]):
                    if c % p:
                        continue
                    s = order(c, p)
                    if s < 2 and rng.random() > 0.02:
                        continue
                    step = p**max(1, F+1-s)
                    for i, x in enumerate(f.x):
                        if i in (j, j+1) or ((x-f.x[j]) % step and (x-f.x[j+1]) % step):
                            continue
                        if f.score(i, j, p) > F:
                            check_one(f, i, j, p, counts)
                            break
    return counts


if __name__ == '__main__':
    print('Small heights', dict(replay()), flush=True)
    print('Larger samples', dict(random_checks()))
