"""Check repeated endpoint coefficients by two exact integer constructions.

Run with --write to regenerate repeat-endpoints.csv. The two published
heights each have a row per class k followed by a total (k = -1). For
each active width u, count every positive multiple below A and one term
at A before merging. After merging, count nonzero (class, denominator)
coefficients. Inner columns use b < A, top columns use b = A.

Each cost sums absolute coefficients divided by sqrt(b*A). The dual
columns in the total row first add coefficients with signs (-1)^k at
each denominator. top_coeff gives the signed coefficient at A, summed
without alternating signs in the total row. The program verifies the
last displayed decimal using integer bounds for reciprocal square roots.

For k = -1, max_cost and max_inner give the sharp costs over all allowed
independent endpoint errors, first with and then without the common
endpoint, in the same normalization. In max_signs and max_inner_signs,
bit k set to 1 means class k has negative sign. Reversing all signs
produces the same cost.
"""
import argparse
import csv
from collections import Counter
from math import isqrt
from pathlib import Path

from interval_overlap import depth, mask
from mix_checks import load
from upper_checks import widths

ROOT = Path(__file__).parent
DATA = ROOT/'repeat-endpoints.csv'
UNIT = 10**30
PLACES = 12


def order(n):
    assert n > 0
    return (n & -n).bit_length()-1


def removal(n):
    """Use the odd-part formula independently of the depth recurrence."""
    v = order(n)
    odd = n >> v
    result = 1 << max(v-1, 0)
    p = 3
    while p*p <= odd:
        if odd % p == 0:
            odd //= p
            if odd % p == 0:
                return 0
            result = -result
        p += 2
    return result if odd == 1 else -result


def expand(sample):
    """Read each width's alternating quotient list directly."""
    A = sample['a']*sample['e']
    before = Counter()
    merged = Counter()
    counts = Counter()
    for u, c in widths(sample).items():
        k = order(u)
        t = (A-1)//u
        counts[k, False] += t
        counts[k, True] += 1
        before[k, A] += abs(c)
        merged[k, A] += c if t % 2 == 0 else -c
        for q in range(1, t+1):
            b = u*q
            before[k, b] += 2*abs(c)
            merged[k, b] += 2*c if q % 2 else -2*c
    return counts, before, {kb: v for kb, v in merged.items() if v}


def sparse(sample):
    """Expand only the doubling chains from jumps of the band weight.

    Setting all endpoint values to one makes each width contribute its
    coefficient once. Compute these class totals from the band jumps
    and the two correction terms. Subtracting the interior coefficients
    then gives the coefficient at A in each class.
    """
    Q, K, r, d, e = (sample[key] for key in 'akrde')
    A = Q*e
    assert Q % 15 == 0 and K == Q//3-1
    assert r < d < e <= 2*r and A <= (Q+1)*d
    assert [i for i in range(r+1, e+1) if removal(i)] == [d, e]
    w = {q: sum(removal(i)*mask(q//i) for i in range(1, K+1))
         for q in range(Q, 2*Q)}
    c = w[Q]*removal(d)
    assert c == sample['c']
    mass = Counter()
    for i in range(1, r+1):
        mass[order(i)] += removal(i)
    total = Counter()
    total[order(A)] += c
    total[order(Q*d)] -= c
    result = Counter()
    for p in range(Q, 2*Q+1):
        jump = w.get(p-1, 0)-w.get(p, 0)
        if not jump:
            continue
        v = order(p)
        for j, weight in mass.items():
            total[v+j] += weight*jump
        b = p
        t = 0
        while b < A:
            for j in range(t+1):
                term = 2*jump*(1 << max(j-1, 0))
                result[v+j, b] += term if j == t else -term
            b *= 2
            t += 1
    for (k, _), value in result.items():
        total[k] -= value
    for k, value in total.items():
        result[k, A] = value
    return {kb: v for kb, v in result.items() if v}


def check_sample(sample):
    counts, before, after = expand(sample)
    assert after == sparse(sample)
    assert all(abs(value) <= before[kb] for kb, value in after.items())
    assert sum(after.values()) == 0
    return counts, before, after


def test_small():
    """Synthetic depths, including a zero correction and gaps on both sides."""
    gaps = set()
    cases = [(1, 14), (1, 17), (1, 34), (1, 47), (1, 48), (2, 97),
             (3, 168), (4, 241), (5, 74), (6, 89)]
    for L, r in cases:
        a, k = 15*L, 5*L-1
        _, b = depth(r, 2*r)
        d, e, *_ = [i for i in range(r+1, 2*r+1) if b[i]]
        gaps.add((d-r, e-d))
        check_sample(dict(a=a, k=k, r=r, d=d, e=e, c=-b[d]*removal(k+1)))
    assert {(1, 1), (4, 1), (1, 3), (2, 2), (3, 2)} <= gaps
    print(f'{len(cases)} synthetic cases checked, including gaps {sorted(gaps)}')


def rounded(lo, error):
    """Return the unique nearest decimal for a nonnegative enclosure."""
    unit = UNIT//10**PLACES
    v = (lo+unit//2)//unit
    assert v == (lo+error+unit//2)//unit
    return f'{v//10**PLACES}.{v%10**PLACES:0{PLACES}d}'


def maxima(after, A, n):
    """Certify the maximizing sign choices for both published examples.

    Choose signs for the classes, then let every denominator follow the
    sign of its combined coefficient. The resulting maximum over sign
    choices is exact for independent errors of magnitude at most 1/sqrt(b).
    Fix the class with the most terms to +1 by global sign symmetry.
    Gray-code traversal flips a single class per step.
    """
    # Term weights use floor(UNIT / sqrt(b*A)). For any sign choice the
    # total rounding error is at most sum |D| in units of 1/UNIT.
    terms = [[] for _ in range(n)]
    columns = Counter()
    err_inner = err_top = 0
    for (k, b), value in after.items():
        terms[k].append((b, value))
        columns[b] += value
        if b == A:
            err_top += abs(value)
        else:
            err_inner += abs(value)
    weights = {b: isqrt(UNIT**2//(b*A)) for b in columns}
    # Switching the two highest classes improves the full cost. For the
    # interior alone, alternating signs suffice. Class 17 is absent there.
    assert n == 18 and all(b == A for b, _ in terms[17])
    flip_order = sorted(range(n), key=lambda k: len(terms[k]))
    fixed = flip_order[-1]
    alternating = sum(1 << k for k in range(1, n, 2))
    if alternating >> fixed & 1:
        alternating ^= (1 << n)-1
    expected = alternating ^ (3 << 16)
    assert fixed < 16
    inner = sum(abs(v)*weights[b] for b, v in columns.items() if b != A)
    signs = 0
    winner = winner_inner = -1
    rival = rival_inner = -1
    for i in range(1 << (n-1)):
        if i:
            k = flip_order[order(i)]
            signs ^= 1 << k
            direction = -2 if signs >> k & 1 else 2
            for b, value in terms[k]:
                prev = columns[b]
                columns[b] += direction*value
                if b != A:
                    inner += (abs(columns[b])-abs(prev))*weights[b]
        total = inner+abs(columns[A])*weights[A]
        if signs == expected:
            winner = total
        else:
            rival = max(rival, total)
        if signs == alternating:
            winner_inner = inner
        elif signs != alternating ^ (1 << 17):
            rival_inner = max(rival_inner, inner)
    # Strict interval separation proves the choices, including the tie
    # above from the last class with no interior coefficients.
    err = err_inner+err_top
    assert winner > rival+err and winner_inner > rival_inner+err_inner
    return dict(max_cost=rounded(winner, err), max_inner=rounded(winner_inner, err_inner),
                max_signs=expected, max_inner_signs=alternating)


def summary(sample):
    counts, before, after = check_sample(sample)
    m = sample['m']
    A = sample['a']*sample['e']
    U = 2*sample['a']*sample['r']
    classes = range(U.bit_length())
    assert 0 < max(k for k, _ in before) < len(classes)
    after_counts = Counter((k, b == A) for k, b in after)
    dual = Counter()
    for (k, b), value in after.items():
        dual[b] += value if k % 2 == 0 else -value
    # Accumulate a lower bound and maximum rounding error. Since
    # floor(UNIT/sqrt(b*A)) is exact, the per-term error is < |value|.
    lower = Counter()
    errors = Counter()
    for key, table in [('before', before), ('after', after),
                       ('dual', {(-1, b): v for b, v in dual.items()})]:
        for (k, b), value in table.items():
            v = abs(value)*isqrt(UNIT**2//(b*A))
            for cls in ([k, -1] if k != -1 else [-1]):
                pos = (key, cls, b == A)
                lower[pos] += v
                errors[pos] += abs(value)
    for table in (counts, after_counts):
        for top in (False, True):
            table[-1, top] = sum(table[k, top] for k in classes)
    for k in [*classes, -1]:
        row = {'m': m, 'k': k, 'A': A}
        for suffix, selection in [('', (False, True)), ('_inner', (False,)), ('_top', (True,))]:
            for name, table in [('before', counts), ('after', after_counts)]:
                row[name+suffix+'_count'] = sum(table[k, top] for top in selection)
        for name in ('before', 'after', 'dual'):
            lo, hi = (lower[name, k, t] for t in (False, True))
            e, f = (errors[name, k, t] for t in (False, True))
            show = name != 'dual' or k == -1
            row[name] = rounded(lo+hi, e+f) if show else ''
            row[name+'_inner'] = rounded(lo, e) if show else ''
            row[name+'_top'] = rounded(hi, f) if show else ''
        row['top_coeff'] = (after.get((k, A), 0) if k != -1
                            else sum(after.get((i, A), 0) for i in classes))
        if k == -1:
            row.update(maxima(after, A, len(classes)))
            assert row['max_inner'] == row['dual_inner']
        else:
            row.update(max_cost='', max_inner='', max_signs='', max_inner_signs='')
        yield row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    test_small()
    samples = load(ROOT/'mix-examples.csv')
    assert [s['m'] for s in samples] == [69694507, 87931248]
    rows = [row for sample in samples for row in summary(sample)]
    fields = ('m k A before_count after_count before_inner_count after_inner_count '
              'before_top_count after_top_count before after before_inner after_inner '
              'before_top after_top dual dual_inner dual_top top_coeff '
              'max_cost max_inner max_signs max_inner_signs').split()
    if args.write:
        with DATA.open('w', newline='') as f:
            writer = csv.DictWriter(f, fieldnames=fields, lineterminator='\n')
            writer.writeheader()
            writer.writerows(rows)
    with DATA.open(newline='') as f:
        reader = csv.DictReader(f)
        assert reader.fieldnames == fields
        assert list(reader) == [{k: str(v) for k, v in row.items()} for row in rows]
    for row in rows:
        if row['k'] == -1:
            print(row)


if __name__ == '__main__':
    main()
