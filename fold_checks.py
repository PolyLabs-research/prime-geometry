"""Check complete families of multiples against direct column sums and draw a small example.

Run from the repository root with Python 3.10 or later.

    g++ -std=c++17 -O3 -Wall -Wextra -ftrapv fold_scan.cpp -o /tmp/fold-scan
    /tmp/fold-scan < direct-scan.csv > /tmp/fold-scan.csv
    python3 fold_checks.py /tmp/fold-scan.csv --scanner /tmp/fold-scan
"""

import argparse
import csv
import io
import subprocess
from collections import Counter
from itertools import accumulate, groupby
from math import fsum, gcd, lcm, lgamma, log
from pathlib import Path

from divisor_periods import primes_through
from figures import BLUE, CORAL, GOLD, GRID, INK, MUTED, PAPER, Figure
from row_checks import OFFSET, mangoldt

ROOT = Path(__file__).parent
FIELDS = ('tail', 'mult2', 'mult3', 'mult6', 'odd', 'coprime6')
COLUMNS = ('m', 'n', 'D', 'count2', 'count3', 'count6')
MODULI = (*range(2, 25), 30, 36, 72, 210)


def weights(limit):
    mu = [0, 1]
    for k in range(2, limit+1):
        mu.append(-sum(mu[d] for d in range(1, k) if k%d == 0))
    return mu


def fold(q, D, mu):
    """Collect the coefficients of each spacing. Check also the divisor formula."""
    raw = Counter()
    for d in range(1, D+1):
        raw[lcm(q, d)] += mu[d]
    result = {u:v for u,v in raw.items() if v}
    by_core = {}
    for d in range(1, D+1):
        if gcd(d,q) == 1:
            v = mu[d] * sum(mu[a] for a in range(1,D//d+1) if q%a == 0)
            if v:
                by_core[q*d] = v
    assert result == by_core
    assert all(u>D and u%q == 0 for u in result)
    return result


def integer_checks(D, limit, mu):
    c = [0] + [sum(mu[d] for d in range(1,D+1) if k%d == 0) for k in range(1,limit+1)]
    assert c[1:D+1] == [1]+[0]*(D-1)
    for k in range(2,limit+1,2):
        assert c[k] == sum(mu[d] for d in range(D//2+1,D+1) if d%2 and k%d == 0)
        if 2*(D+1) <= k < 3*(D+1):
            r = k//2
            assert c[k] == -mu[k]-mu[r]
            if r%2:
                assert c[k] == 0
    families = {q:fold(q,D,mu) for q in MODULI}
    for q,entries in families.items():
        lifted = [0]*(limit+1)
        for u,v in entries.items():
            for k in range(u,limit+1,u):
                lifted[k] += v
        assert lifted == [c[k] if k%q == 0 else 0 for k in range(limit+1)]
    for p in (2,3):
        assert families[p] == {p*d:mu[d] for d in range(D//p+1,D+1) if d%p and mu[d]}
    # Moving to multiples of 6 preserves the number of surviving spacings.
    assert families[6] == {lcm(3,u):v for u,v in families[2].items()}
    assert len(families[6]) == len(families[2])
    return c,families


def check_report(row, ref, tol):
    assert all(int(row[k]) == int(ref[k]) for k in COLUMNS)
    assert all(abs(float(row[k])-float(ref[k])) < tol for k in FIELDS)
    assert 0 <= float(row['max_gap']) < tol


def small_checks(scanner):
    limit = 192
    mu = weights(limit)
    psi = list(accumulate(mangoldt(limit)))
    H = [0.] + list(accumulate(1/i for i in range(1,limit+1)))
    cases = []
    inputs = ['m,n,D,rows,pi,theta_error,powers,blocks,prime_sum,area,tail,residual']
    for D in range(1,33):
        c,families = integer_checks(D,limit,mu)
        counts = {f'count{q}': len(families[q]) for q in (2,3,6)}
        for n in range(1,limit+1):
            terms = [c[k]*(psi[n//k]-n/k+OFFSET) if k>D else 0. for k in range(n+1)]
            B = [0.] + [lgamma(n//u+1)-n/u*H[n//u]+OFFSET*(n//u) for u in range(1,n+1)]
            for q,entries in families.items():
                lhs = fsum(terms[q::q])
                rhs = fsum(v*B[u] for u,v in entries.items() if u<=n)
                assert abs(lhs-rhs) < 1e-9, (n,D,q,lhs,rhs)
            tail = fsum(terms)
            odd = fsum(terms[1::2])
            coprime6 = fsum(x for k,x in enumerate(terms) if gcd(6,k)==1)
            assert abs(tail-fsum(terms[2::2])-odd) < 1e-9
            assert abs(odd-fsum(terms[3::3])+fsum(terms[6::6])-coprime6) < 1e-9
            if scanner:
                inputs.append(f'0,{n},{D},{n//(D+1)},0,{psi[n]-n},0,0,0,0,{tail},0')
                cases.append(dict(m=0,n=n,D=D,tail=tail,odd=odd,coprime6=coprime6,
                                  **counts,**{f'mult{q}':fsum(terms[q::q]) for q in (2,3,6)}))
    if scanner:
        output = subprocess.run([scanner.resolve()], input='\n'.join(inputs)+'\n', text=True,
                                check=True, capture_output=True).stdout
        for row,ref in zip(csv.DictReader(io.StringIO(output)),cases,strict=True):
            check_report(row,ref,1e-8)
    print(f'{32*limit:,} small endpoints × {len(MODULI)} moduli. All checks passed.')


def survivors(n, primes):
    """Count k through n with no selected prime divisor by exact inclusion-exclusion."""
    if not primes:
        return n
    p = primes[-1]
    return survivors(n,primes[:-1])-survivors(n//p,primes[:-1])


def density(data):
    for D in range(1,33):
        primes = list(primes_through(D))[:8]
        assert survivors(192,primes) == sum(
            all(k%p for p in primes) for k in range(1,193))
    for r in data:
        n,D = int(r['n']),int(r['D'])
        primes = list(primes_through(int(log(D))))
        factor = 2**len(primes)
        smaller = D//factor
        assert 1 <= smaller and factor*smaller <= D
        kept = survivors(n,primes)-survivors(D,primes)
        print(f'n={n:,}  primes through {primes[-1]}  '
              f'kept={kept:,}/{n-D:,}  removed={1-kept/(n-D):.5%}  '
              f'reduced cutoff={smaller:,}')


def diagram():
    D,n = 16,96
    mu = weights(n)
    c,families = integer_checks(D,n,mu)
    assert families[2] == {22:-1,26:-1,30:1}
    fig = Figure(620,'Which columns survive the fold?',
                 'With cutoff 16, four pairs of opposite Möbius weights cancel. The only '
                 'remaining spacings on the even columns are 22 and 26 with weight minus one '
                 'and 30 with weight plus one.')
    fig.label(40,53,'What survives on the even columns?',36,bold=True)
    fig.label(40,91,'Cutoff D = 16. Any odd divisor d and its double reach exactly the same even columns.',21,MUTED)
    fig.line(40,113,960,113)
    rows = [(153,'Odd divisor  d'),(203,'Weight of  d'),(259,'Weight of  2d'),(314,'Spacing  2d'),(362,'Net weight')]
    for y,label in rows:
        fig.label(40,y,label,20,INK if y==362 else MUTED,bold=y==362)
    fig.line(40,285,960,285)
    fig.line(40,385,960,385)
    def weight(x,y,v):
        colour = BLUE if v>0 else CORAL
        fig.add('rect',x=x-26,y=y-25,width=52,height=34,rx=8,fill=colour)
        fig.label(x,y,'+1' if v==1 else '−1',20,PAPER,'middle',bold=True,mono=True)
    for i,d in enumerate(d for d in range(1,D+1,2) if mu[d]):
        x = 272+105*i
        fig.label(x,153,d,21,INK,'middle',bold=True,mono=True)
        weight(x,203,mu[d])
        if 2*d<=D:
            fig.line(x,214,x,232,GRID,3)
            weight(x,259,mu[2*d])
        else:
            fig.label(x,259,'outside',18,MUTED,'middle')
        v = families[2].get(2*d,0)
        fig.label(x,314,2*d,21,GOLD if v else MUTED,'middle',bold=bool(v),mono=True)
        if v:
            weight(x,362,v)
        else:
            fig.label(x,362,'0',21,MUTED,'middle',mono=True)
    fig.label(40,423,'Even columns k from 18 through 96',22,bold=True)
    fig.label(960,423,'Only nonzero weights are coloured.',19,MUTED,'end')
    for i,k in enumerate(range(D+2,n+1,2)):
        x=52+23*i
        v=c[k]
        fig.dot(x,478,8 if v else 4, BLUE if v>0 else CORAL if v else GRID)
        if v:
            fig.label(x,462 if v<0 else 507,k,17,INK,'middle',mono=True)
    fig.line(40,528,960,528)
    fig.label(40,570,'Even contribution',23,bold=True)
    fig.label(960,570,'−B(n, 22) − B(n, 26) + B(n, 30)',25,GOLD,'end',bold=True,mono=True)
    fig.label(40,601,'B(n, u) sums the values at all multiples of u through n. Divisors with zero weight are omitted.',19,MUTED)
    fig.save('fold-strips.svg')


def read(path):
    with path.open() as source:
        return list(csv.DictReader(source))


def samples(path):
    data = read(path)
    for row,ref,base in zip(data,read(ROOT/'fold-scan.csv'),read(ROOT/'direct-scan.csv'),strict=True):
        check_report(row,ref,1e-4)
        assert all(row[k]==base[k] for k in ('m','n','D'))
        assert row['count2'] == row['count6']
        assert abs(float(row['tail'])-float(base['tail'])) < 1e-4
        tail,t2,t3,t6,odd,rem = (float(row[k]) for k in FIELDS)
        assert abs(tail-t2-odd)<1e-8 and abs(odd-t3+t6-rem)<1e-8
    density(data)
    print('Combined readings at y and V, with weights 2 and −1')
    for m,group in groupby(data,lambda row:int(row['m'])):
        ys = list(group)
        assert len(ys)<=2 and int(ys[0]['n'])>=int(ys[-1]['n'])
        print(f'm={m:,}   ' + '   '.join(f'{k}={2*float(ys[0][k])-float(ys[-1][k]):,.3f}'
                                         for k in FIELDS))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scan',nargs='?',type=Path,default=ROOT/'fold-scan.csv')
    parser.add_argument('--scanner',type=Path,help='also test a compiled fold_scan.cpp on small inputs')
    args = parser.parse_args()
    small_checks(args.scanner)
    samples(args.scan)
    diagram()
