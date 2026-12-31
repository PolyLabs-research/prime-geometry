"""Verify period predictions using the original column recurrence and small tables."""

from collections import Counter
from itertools import product
from fractions import Fraction
from math import gcd, lcm, prod

from growth import exponent, family_max
from partitions import partitions
from periods import (branch, contenders, local_tables, predict, shortest_period,
                     staircase_fast, staircase_period, triangular, _obstruction)
from quasi import analyse, evaluate, shortest


# Individual values established before the local search was implemented.
BASELINE = {0: 1, 1: 1, 2: 2, 3: 4, 4: 30, 5: 504, 6: 72, 7: 2200,
            8: 360360, 9: 360360, 10: 720, 11: 1927800, 12: 268606800,
            13: 268875406800, 14: 6184134356400, 15: 25200, 16: 384274800,
            17: 104809030326000, 18: 7581186526914000, 19: 166786103592108000,
            20: 2835363761065836000, 21: 151200, 26: 141435116204418360324000,
            27: 6647450461607662935228000}


def raw_column(parts, n):
    # Retain every layer, including those without an extra pair. No row compression.
    h, layers = n, []
    for size in range(1, parts[0]+1):
        h += 1 - 2*sum(x >= size for x in parts)
        layers.append((h, parts.count(size)))
    length, peaks, d = 1, 0, 1
    for h, marks in reversed(layers):
        z = h if marks else 1
        d = gcd(d*z, length)
        peaks = z*peaks + marks*length
        length = z*length + 2*peaks
    return length, gcd(n*d, length)


def check_budget(b):
    info = predict(b)
    if b in BASELINE:
        assert info.period == BASELINE[b]
    if b == 0:
        return info
    fs = contenders(b)
    if b <= 27:
        assert {f.parts for f in fs} == {p for p in partitions(b, b) if len(set(p)) == exponent(b)}
    tables = local_tables(b, fs)
    for n in [0, 1, 2*b, 2*b+1, 10**30+b]:
        for i, f in enumerate(fs):
            num, d = raw_column(f.parts, n)
            assert num == evaluate(f.numerator, n)
            assert d == f.divisor(n) == prod(rows[n % len(rows)][i] for rows in tables.values())
            if n >= 2*b:
                assert num == d * family_max(n, f.parts)
    # Independently evaluate a failure of each prime shift.
    def label(n):
        d, i = min((raw_column(f.parts, n)[1], i) for i, f in enumerate(fs))
        return d, fs[i].numerator

    remaining = info.period
    for p, n in info.witnesses.items():
        assert remaining % p == 0 and label(n) != label(n+info.period//p)
        while remaining % p == 0:
            remaining //= p
    assert remaining == 1
    return info


def check_nine(full):
    fs = contenders(9)
    # Independent period for each raw divisor over its entire known modulus.
    blocks = [shortest([raw_column(f.parts, n)[1] for n in range(f.modulus())]) for f in fs]
    assert [len(x) for x in blocks] == [168,1144,585,588,360,637,420,364,315,420]
    assert lcm(*map(len, blocks)) == 2522520
    assert all(branch(fs, n)[1] == fs[i].numerator for n, i in [(47,3), (88,5)])
    for i in (3, 5):
        vals = blocks[i]
        assert all(x == vals[(n+360360) % len(vals)] for n, x in enumerate(vals) if n % 7)
        # Each affected family loses on every multiple of seven.
        others = (0,) if i == 3 else (0, 1)
        period = lcm(len(vals), *(len(blocks[j]) for j in others))
        for n in range(0, period, 7):
            assert min(blocks[j][n % len(blocks[j])] for j in others) < vals[n % len(vals)]
    for p in (2,3,5,7,11,13):
        assert branch(fs, 0) != branch(fs, 360360//p)
    if full:
        law = analyse(9, limit=2_522_520)
        assert len(law.branches) == 360360 and len(set(law.branches)) == 30
        wins = Counter(i for i, _ in law.branches)
        assert [wins[i] for i in range(10)] == [
            109934, 151892, 14624, 18846, 7944, 4320, 0, 47520, 4752, 528]
        print("Full nine-twos table matched, including the 30 distinct formulas.")


def check_reduction(b, target, start, rivals, count, bound):
    # A second proof of both missing factors of three. Even when the target
    # has its best possible other local factors one of five rivals beats it.
    fs = contenders(b)
    tables = local_tables(b, fs)
    ternary = tables[3]
    assert len(ternary) == 243
    changes = {(i, r % 81) for i in range(len(fs)) for r in range(243)
               if ternary[r][i] != ternary[r % 81][i]}
    assert changes == {(target, start)}
    choices = []
    for p, rows in tables.items():
        if p == 3:
            rows = rows[start::81]
        ratios = {tuple(Fraction(row[j], row[target]) for j in rivals) for row in rows}
        choices.append([v for v in ratios if not any(
            v != w and all(x <= y for x, y in zip(v, w)) for w in ratios)])
    assert prod(map(len, choices)) == count
    optimum = max(min(prod(terms) for terms in zip(*selection))
                  for selection in product(*choices))
    assert optimum == bound < 1


def check_ties():
    # Synthetic component vectors check equal numerators, constant weights and
    # cases where one family replaces another without changing the formula.
    a = ((1, 2, 4), (2, 1, 4), (1, 4, 1), (4, 1, 1))
    for ranks in [(0,1,2), (0,0,1), (0,1,1), (0,0,0)]:
        for rows in [((3, 1, 1),), ((1,1,1), (1,3,3), (9,1,3))]:
            for step in [1, 2]:
                def best(i, row):
                    return min((x*y, rank) for x, y, rank in zip(a[i], row, ranks))
                change = any(best(i,row) != best(i % step,row)
                             for i, row in product(range(4), rows))
                hit = _obstruction({2: a, 3: rows}, 2, step, ranks)
                assert (hit is not None) == change


if __name__ == "__main__":
    from argparse import ArgumentParser
    if not __debug__:
        raise SystemExit("Run without optimisation to enable checks.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--full-nine", action="store_true", help="also build the old 2,522,520-entry table")
    args = parser.parse_args()
    check_ties()
    check_nine(args.full_nine)
    check_reduction(26, 19, 44, [1,13,16,20,27], 600, Fraction(620,729))
    check_reduction(27, 41, 46, [0,5,15,32,33], 1152, Fraction(7163,7290))
    for k in range(151):
        assert staircase_period(k) == staircase_fast(k) == shortest_period(triangular(k))
        if k <= 18:
            assert predict(triangular(k)).period == staircase_period(k)
    print("Both staircase formulas agree through k = 150. Local divisor check through k = 18.")
    drops = {}
    for b in range(37):
        item = check_budget(b)
        if item.period != item.joint:
            drops[b] = item.joint // item.period
    assert drops == {9: 7, 26: 3, 27: 3}
    print("Checked budgets 0 to 36. Joint periods shorten by these factors", drops)
