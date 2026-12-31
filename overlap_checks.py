"""Verify the overlap counterexample and the two sharp common-run lengths."""

from collections import Counter
from csv import DictReader
from fractions import Fraction
from itertools import product
from json import loads
from math import lcm, prod
from pathlib import Path
import re

from growth import exponent
from loss_checks import check_components
from overlap import Case
from partitions import partitions
from period_checks import raw_column
from periods import (_obstruction, _representatives, _winning_completion,
                     local_tables, triangular)


ROOT = Path(__file__).parent


def verify_blocks(case, expected, count):
    """Recover Lean's input by rational comparisons. Enumerate all products."""
    groups = []
    for p, rows in case.tables.items():
        if p == 3:
            rows = rows[case.start::81]
        choices = {tuple(Fraction(row[j], row[case.target]) for j in case.rivals)
                   for row in rows}
        best = sorted(v for v in choices if not any(
            v != w and all(x <= y for x, y in zip(v, w)) for w in choices))
        if best != [(1,)*len(case.rivals)]:
            groups.append(best)
    assert prod(map(len, groups)) == count
    assert max(min(map(prod, zip(*vs))) for vs in product(*groups)) == expected < 1

    def vector(row):
        denom = lcm(*(x.denominator for x in row))
        return [denom, *(int(x*denom) for x in row)]

    source = (ROOT/"lean"/"OverlapBounds.lean").read_text()
    body = source.split(f"def table{case.budget} : List Block := ", 1)[1].split("\n\n", 1)[0]
    assert loads(re.sub(r"--[^\n]*", "", body)) == [
        [vector(v) for v in group] for group in groups]


def verify_width(case, ids):
    """Replay the optimiser's witness without using the local tables."""
    result = case.compare(ids)
    n = result.width
    assert n % 243 == case.cheap
    left = {i: raw_column(case.fs[i].parts, n)[1] for i in ids}
    # Move to the expensive lift, keeping all the other prime coordinates.
    shift = prod(map(len, case.tables.values()))//3
    m = n+shift if (n+shift) % 243 == case.start else n+2*shift
    assert m % 243 == case.start
    right = {i: raw_column(case.fs[i].parts, m)[1] for i in ids}
    assert left.pop(case.target) == result.target
    assert right.pop(case.target) == 3*result.target
    assert left == right and min(left.values()) == result.nearest
    return result.ratio


def verify_optimum(case, ids, ratio):
    """Independently rule out a strictly better comparison with the old solver."""
    # Place the target last so winning requires strict inequalities.
    # Multiply all rivals by the denominator and the target by the numerator.
    order = [i for i in ids if i != case.target]+[case.target]
    options = []
    for p, rows in case.tables.items():
        if p != 3:
            values = [tuple(row[i] for i in order) for row in rows]
            options.append((len(rows), _representatives(values)))
    cheap = case.tables[3][case.cheap]
    start = tuple(cheap[i]*(ratio.numerator if i == case.target else ratio.denominator)
                  for i in order)
    assert _winning_completion(options, len(order)-1, start) is None


def verify_case(case):
    b, t, r = case.budget, case.target, case.start
    assert {f.parts for f in case.fs} == {p for p in partitions(b, b) if len(set(p)) == 6}
    assert len({f.numerator for f in case.fs}) == len(case.fs)
    rows = case.tables[3]
    assert len(rows) == 243
    assert {(i, n % 81) for n, row in enumerate(rows) for i, d in enumerate(row)
            if d != rows[n % 81][i]} == {(t, r)}
    assert [row[t] for row in rows[r::81]] == [2187, 729, 729]
    assert case.indices[t] == set(range(1, 6))

    if b == 26:
        expected, count = Fraction(77, 81), 384
        length, whole = 2, Fraction(620, 729)
        assert all(x & case.indices[t] for x in case.indices)
    else:
        expected, count = Fraction(217, 243), 432
        length, whole = 4, Fraction(1, 9)
    verify_blocks(case, expected, count)
    small = (t, *case.rivals)
    assert set.intersection(*(case.indices[j] for j in small)) == set(range(2, 2+length))
    assert verify_width(case, small) == expected
    for removed in case.rivals:
        assert verify_width(case, tuple(j for j in small if j != removed)) > 1
    # A single strict win against the entire covering set works for all subsets.
    for lo in range(1, 6-length):
        assert verify_width(case, case.covering(lo, lo+length)) > 1
    assert verify_width(case, case.all) == whole
    verify_optimum(case, case.all, whole)
    print(f"Budget {b}, {count} products. Maximum shared length hiding this change "
          f"is {length}. Best ratio against all rivals is {whole}.")


def verify_windows(case):
    """Check all 21 connected blocks of centres at 26 against their own periods."""
    cores = [set.intersection(*(case.indices[j] for j in case.centres(v, v)))
             for v in range(6)]
    assert cores == [{5-v, 6-v} for v in range(6)]
    losses = []
    for a in range(6):
        for b in range(a, 6):
            ids = case.centres(a, b)
            sub = [case.fs[j] for j in ids]
            tables = local_tables(26, sub)
            joint = prod(map(len, tables.values()))
            period = joint
            # Only the presence of candidate 19 can introduce the 243 period.
            assert (len(tables[3]) == 243) == (case.target in ids)
            if case.target in ids:
                ratio = verify_width(case, ids)
                assert ratio != 1
                if b-a == 3:
                    assert ratio == (Fraction(620, 729), Fraction(403, 243),
                                     Fraction(2821, 1458))[a]
                    verify_optimum(case, ids, ratio)
                if ratio < 1:
                    losses.append((a, b))
                    period //= 3

            def label(n):
                return min((raw_column(f.parts, n)[1], j) for j, f in enumerate(sub))

            # A differing pair at a multiple of period/p rules out that shift.
            for p, rows in tables.items():
                if period % p:
                    continue
                shift = period//p
                if any(label(n) != label(n+shift) for n in (0, 1, 26, 52)):
                    continue
                step = len(rows)//p
                if p == 3 and period < joint:
                    step //= 3
                hit = _obstruction(tables, p, step, list(range(len(sub))))
                assert hit is not None, (a, b, p)
                n, m = hit
                assert (m-n) % shift == 0 and label(n) != label(m)
    assert losses == [(0, 3), (0, 4), (0, 5), (1, 5)]
    print("Checked all 21 consecutive blocks at 26. Blocks losing a factor of three", losses)


def verify_survey():
    rows = []
    for name in ("losses.csv", "losses-extension.csv"):
        with (ROOT/name).open(newline="") as stream:
            rows.extend(DictReader(stream))
    assert [int(row["budget"]) for row in rows] == list(range(1, 121))
    counts = Counter()
    for row in rows:
        b = int(row["budget"])
        k = exponent(b)
        r = b-triangular(k)
        if r:
            counts[min(k-r, 2), row["joint"] == row["period"]] += 1
    assert counts == {(0, False): 2, (0, True): 12, (1, False): 1,
                      (1, True): 12, (2, True): 78}


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimisation to enable checks.")
    check_components()  # Rebuild individual periods from raw columns through 28.
    verify_survey()
    case = Case(26)
    verify_case(case)
    verify_windows(case)
    verify_case(Case(27))
