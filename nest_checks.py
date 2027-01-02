"""Check three complete depths of shell contributions for the two front examples.

Read nest-samples.csv or compare a freshly generated CSV with the saved file.
Use --write to refresh nest-costs.csv. Every cost is an outward interval in
billionths, with no division by 2 or by S in the CSV. The terminal vector
includes the raw common term and all depths >= j. powers=1 uses ψ and 0 uses θ.
No earlier depth is inferred.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

from common_checks import UNIT, absolute, add, check_logs, interval, load, percent, save, scale, target
from interval_overlap import row_weights
from nest_powers import higher_powers
from repeat_checks import order, expand
from upper_checks import widths

ROOT = Path(__file__).parent
SAMPLES = ROOT/'nest-samples.csv'
COSTS = ROOT/'nest-costs.csv'
DEPTHS = (6, 7, 8)
CLASSES = range(18)


def validate(samples):
    check_logs()
    unit = 1 << 58
    tail = Fraction(2*unit, 5*2**65)/(1-Fraction(1, 2**26))
    assert 38+91+2*(1+Fraction(2, 3)+1)+tail < 150
    prev = 0
    for r in sorted(samples, key=lambda r: r['n']):
        m,b,n,primes,lo,hi = (r[key] for key in ('m','b','n','primes','lo','hi'))
        assert n == m*m//b and n < 1 << 39 and prev < primes
        prev = primes
        assert 150*primes*UNIT <= (hi-lo)*unit < 150*primes*UNIT+2*unit
    assert len({(r['m'], r['b']) for r in samples}) == len(samples)


def check(example, samples, old, powers=None):
    m, Q, K, r, d, e = (example[key] for key in 'makrde')
    A = Q*e
    assert r < d < e <= 2*r and A <= (Q+1)*d and 128*2*Q < A <= 512*Q
    locations = range(Q, 2*Q+1)
    keys = {min(p << l, A) for p in locations for l in DEPTHS}
    data = {r['b']: r for r in samples if r['m'] == m}
    assert set(data) == keys
    x = {b: interval(row, '') for b, row in data.items()}
    assert data[A]['n'] == example['rows'] and data[A]['primes'] == example['primes']
    assert {interval(row, 'theta') for row in old if row['m'] == m} == {x[A]}
    if powers is not None:
        x = {b: add([v, powers[data[b]['n']]]) for b, v in x.items()}
    raw = Counter()
    for u,w in widths(example).items():
        raw[order(u)] += w
    assert set(raw).issubset(CLASSES)
    common = {k: scale(x[A], raw[k]) for k in CLASSES}
    w = row_weights(K, 2*Q)
    w[Q-1] = w[2*Q] = 0
    jumps = {p: w[p-1]-w[p] for p in locations}
    def value(coeff):
        return add([scale(x[b], c) for b, c in coeff.items() if c] or [(0,0)])
    def norm(vector):
        return add(absolute(v) for v in vector.values())
    def save_cost(row, field, bounds):
        row[field+'_lo'], row[field+'_hi'] = bounds

    # The first route uses disjoint shells and their explicit class lists.
    by_depth = {}
    for l in DEPTHS:
        groups = defaultdict(Counter)
        alone = []
        coeffs = defaultdict(Counter)
        for p, J in jumps.items():
            b, c = min(p << l, A), min(p << (l+1), A)
            if b == c or not J:
                continue
            h = order(p)
            groups[h][b] += J
            groups[h][c] -= J
            weights = [(1 << max(i-1,0))*(1+i-l) for i in range(l+1)]
            assert weights[-2] == 0 and sum(weights) == 1
            assert sum(map(abs, weights)) == (1 << l)-1
            part = add([x[b], scale(x[c],-1)])
            alone.append(scale(absolute(part), 2*abs(J)*((1 << l)-1)))
            for i,v in enumerate(weights):
                assert h+i in CLASSES
                coeffs[h+i][b] += 2*J*v
                coeffs[h+i][c] -= 2*J*v
        signed = {k: value(coeffs[k]) for k in CLASSES}
        grouped = scale(add(absolute(value(v)) for v in groups.values()), 2*((1 << l)-1))
        by_depth[l] = (add(alone), grouped, norm(signed), coeffs)

    # Independently apply the old point coefficients to each chain with
    # its earlier samples held fixed at depth j. At j=0 this expansion
    # is the original matrix, even where Q and 2Q share a denominator.
    def direct(j):
        out = Counter({(k,A): raw[k] for k in CLASSES})
        for p,J in jumps.items():
            h = order(p)
            t = 0
            while p << t < A:
                b = min(p << max(j,t), A)
                for i in range(t+1):
                    v = 2*J*(1 << max(i-1,0))*(1 if i == t else -1)
                    out[h+i,b] += v
                    out[h+i,A] -= v
                t += 1
        return {kb: v for kb,v in out.items() if v}
    full = direct(0)
    assert full == expand(example)[2]
    # Here u = 512 * 256 is above A. The selected class reads the
    # common endpoint alone for every measured cut, including t = 8.
    assert (1 << (r.bit_length()-1)) == 256 and A < 512*256
    assert {b:v for (k,b),v in full.items() if k == 17} == {A:24576}
    s = target(m)
    label = 'psi' if powers is not None else 'theta'
    print(f'{label}   m={m:,}   {len(keys)} distinct samples. All costs as percentages of S.')
    print('cut     separate    by (h,l)    by depth     terminal')
    for j in DEPTHS:
        tail = [by_depth[l] for l in DEPTHS if l >= j]
        result = Counter({(k,A): raw[k] for k in CLASSES})
        for _,_,_,vec in tail:
            for k,z in vec.items():
                for b,c in z.items():
                    result[k,b] += c
        assert direct(j) == {kb:v for kb,v in result.items() if v}
        assert {b:v for (k,b),v in result.items() if k == 17 and v} == {A:24576}
        signed = {k:value({b:result[k,b] for b in keys}) for k in CLASSES}
        row = {'m':m, 'powers':int(powers is not None), 'cut':j}
        save_cost(row,'common',norm(common))
        totals = [add([norm(common)]+[part[i] for part in tail]) for i in range(3)]+[norm(signed)]
        for name, cost in zip(('separate','grouped','depth','terminal'),totals):
            save_cost(row,name,cost)
        for k in CLASSES:
            save_cost(row,'class'+str(k),signed[k])
        assert all(a[0] > b[1] for a,b in zip(totals,totals[1:]))
        print(f'{j:3}', *(f'{percent(cost,s,4):>11}' for cost in totals))
        yield row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scan', nargs='?', type=Path)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    if args.scan:
        assert args.scan.read_bytes() == SAMPLES.read_bytes()
    samples = load(SAMPLES)
    validate(samples)
    old = load(ROOT/'class-endpoint.csv')
    examples = load(ROOT/'mix-examples.csv')
    assert {r['m'] for r in samples} == {s['m'] for s in examples} == {69694507,87931248}
    powers = higher_powers(r['n'] for r in samples)
    assert all(0 < lo <= hi <= lo+1 for lo,hi in powers.values())
    rows = [row for example in examples for source in (None,powers)
            for row in check(example,samples,old,source)]
    if args.write:
        save(COSTS, rows)
    assert load(COSTS) == rows


if __name__ == '__main__':
    main()
