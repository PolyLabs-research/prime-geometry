"""How many prime divisibility tests single out a chosen pair of pairs?

Keep a split only if its divisor avoids each tested prime. Vary the
pair count over all residues and count how many splits must survive.
Only first digits matter, so this is a finite exhaustive calculation.
"""

from collections import defaultdict
from math import gcd, prod
from pathlib import Path

from divisor_periods import primes_through
from periods import contenders, triangular
from square_core import build

BALANCED = 72400934821638644484477305972021192348137
NEARBY = 10378333534658905022540816384705243043476


def paired(k):
    """All positive splits at the end of row k, ordering each pair once."""
    return {(a, b, k-a-b-e, e): build(k, [a, b], [k-a-b-e, e])
            for a in range(1, k) for b in range(a, k-a)
            for e in range(1, (k-a-b)//2+1)}


def tests(k, splits, goal):
    """One bit per split. Only return tests keeping the target."""
    target = 1 << list(splits).index(goal)
    for q in primes_through(k*(k+3)):
        excluded = defaultdict(int)
        for i, f in enumerate(splits.values()):
            # With no matching offset the divisor is a unit.
            for j in {x % q for x in f.offsets}:
                if f.divisor(j) % q == 0:
                    excluded[j] |= 1 << i
        for j, mask in excluded.items():
            if not mask & target:
                yield q, j, mask


def minima(k, splits, goal, depth):
    """Exact minimum survivors after at most h tests, h=0,...,depth."""
    choices = sorted(tests(k, splits, goal), key=lambda t: -t[2].bit_count())
    best = [len(splits)]*(depth+1)

    def visit(start, keep, used):
        h = len(used)
        count = keep.bit_count()
        for i in range(h, depth+1):
            best[i] = min(best[i], count)
        if h == depth or count == 1:
            return
        for idx in range(start, len(choices)):
            q, _, mask = choices[idx]
            # Every remaining test removes at most this many, including
            # overlaps. Stop only if no remaining depth can improve.
            size = mask.bit_count()
            if all(best[i] <= max(1, count-(i-h)*size) for i in range(h+1, depth+1)):
                break
            if q not in used and keep & mask:
                visit(idx+1, keep & ~mask, used+(q,))

    visit(0, (1 << len(splits))-1, ())
    return best


def example(k, goal, n, primes, residue, path, optimal, first, second, overall, units):
    budget = triangular(k)+k
    splits = paired(k)
    assert n % prod(primes) == residue
    values = {z: f.divisor(n) for z, f in splits.items()}
    assert sorted(values.values())[:2] == [first, second]
    assert values[goal] == first
    left = list(splits)
    sizes = [len(left)]
    for q in primes:
        left = [z for z in left if values[z] % q]
        sizes.append(len(left))
    assert sizes == path and left == [goal]
    # The exhibited tests attain one survivor. Check every smaller depth.
    assert minima(k, splits, goal, len(primes)-1) + [1] == optimal
    full = [f.divisor(n) for f in contenders(budget)]
    assert sorted(full)[:2] == [first, overall]
    assert sum(gcd(v, prod(primes)) == 1 for v in full) == units
    loss = k*(2*budget-k)
    assert n >= 4*budget and n > loss*(first+1)+budget*first and n > loss+2*first
    print(f'{budget} twos, {goal}. At the example width {sizes}. '
          f'Best over all widths {optimal}. Divisor {first:,} wins among {len(full):,}.',
          flush=True)


def examples():
    example(20, (5, 5, 5, 5), BALANCED, (7, 13, 17, 83, 193), 1089292,
            [285, 59, 23, 9, 2, 1], [285, 59, 19, 6, 2, 1], 15360, 15641600, 18048, 589)
    example(21, (5, 5, 6, 5), NEARBY, (5, 7, 19), 411,
            [330, 30, 5, 1], [330, 30, 5, 1], 16384, 1146880, 192512, 2979)

    # At the survey width, any prime absent from the target is also
    # absent from each of the six divisors supported on 2, 3 and 5.
    data = Path(__file__).with_name('paired-widths.txt')
    n = next(int(line.split()[-1]) for line in data.read_text().splitlines()
             if line.startswith('20 5 5 5 5 '))
    values = {z: f.divisor(n) for z, f in paired(20).items()}
    assert values[5, 5, 5, 5] == 15360 == 2**10*3*5
    supported = []
    for z, v in values.items():
        for q in (2, 3, 5):
            while v % q == 0:
                v //= q
        if v == 1:
            supported.append(z)
    assert len(supported) == 6 and (5, 5, 8, 2) in supported
    assert values[5, 5, 8, 2] == 1474560


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    examples()
