"""Compare odd columns and the corrected odd-row sum.

    g++ -std=c++17 -O3 -Wall -Wextra -ftrapv fold_odd.cpp -o /tmp/fold-odd
    /tmp/fold-odd < fold-scan.csv > /tmp/fold_odd.csv
    python3 fold_odd_checks.py /tmp/fold_odd.csv --scanner /tmp/fold-odd
"""

import argparse
import csv
import io
import subprocess
from itertools import accumulate, groupby
from math import fsum, lgamma, log
from pathlib import Path

from fold_checks import ROOT, read, weights
from row_checks import OFFSET, mangoldt


def odd_count(t,d):
    return t//d-t//(2*d)


def logs(n,d):
    return lgamma(n//d+1)-lgamma(n//(2*d)+1)


def check_report(row,ref,tol):
    for k in ('m','n','D','L','J','retained_powers'):
        assert int(row[k]) == int(ref[k])
    for k in ('a','b','odd_area','all_rows','early','even_after_L','kept','residual'):
        assert abs(float(row[k])-float(ref[k])) < tol, (k,row[k],ref[k])


def small_checks(scanner):
    limit = 192
    mu = weights(limit)
    lam = mangoldt(limit)
    psi = list(accumulate(lam))
    inputs = ['m,n,D,tail,mult2,mult3,mult6,odd,']
    cases = []
    for D in range(1,33):
        H = 2*D+1
        divs = range(1,D+1,2)
        s = fsum(mu[d]/d for d in divs)
        z = fsum(mu[d]/d*log(H/d) for d in divs)-2
        a,b = H*(s+z/log(3)),-3*H*z/log(3)
        c = [sum(mu[d] for d in range(1,D+1) if k%d == 0) if k>D and k%2 else 0
             for k in range(limit+1)]
        C = list(accumulate(c))
        # Each subtraction removes an entire family of odd multiples.
        g = [c[k]-(a if k%H == 0 else 0)-(b if k%(3*H) == 0 else 0) if k%2 else 0
             for k in range(limit+1)]
        G = list(accumulate(g))
        for t in range(1,limit+1):
            assert C[t] == sum(mu[d]*odd_count(t,d) for d in divs)-1
            if t%2 == 0:
                assert G[t] == G[t-1]
            if t < 3*(D+1):
                assert abs(G[t]+sum(mu[k] for k in range(D+1,t+1) if k%2)
                           +(a if t>=H else 0)) < 1e-9
            assert abs(G[t]-(C[t]-a*odd_count(t,H)-b*odd_count(t,3*H))) < 1e-9
        for n in range(1,limit+1):
            # Vary the initial interval independently of the divisor cutoff.
            m = n+D
            L,J = int(log(m))+1,n//(D+1)
            terms = [lam[j]*G[n//j] for j in range(1,J+1)]
            kept = [v for j,v in enumerate(terms,1) if j>L and j%2]
            early = fsum(terms[:L])
            even = fsum(v for j,v in enumerate(terms,1) if j>L and not j%2)
            odd = fsum(c[k]*(psi[n//k]-n/k+OFFSET) for k in range(1,n+1))
            area = fsum(c[k]*(n/k-OFFSET) for k in range(1,n+1))
            raw = fsum(g[k]*psi[n//k] for k in range(1,n+1))
            assert abs(raw-fsum(terms)) < 1e-9
            assert abs(raw-odd-area+a*logs(n,H)+b*logs(n,3*H)) < 1e-9
            if scanner:
                inputs.append(f'{m},{n},{D},0,0,0,0,{odd},')
                cases.append(dict(m=m,n=n,D=D,L=L,J=J,retained_powers=sum(
                    lam[j]>0 for j in range(L+1,J+1) if j%2),a=a,b=b,
                    odd_area=area,all_rows=raw,early=early,even_after_L=even,
                    kept=fsum(kept),residual=0))
    if scanner:
        output = subprocess.run([scanner.resolve()],input='\n'.join(inputs)+'\n',text=True,
                                check=True,capture_output=True).stdout
        for row,ref in zip(csv.DictReader(io.StringIO(output)),cases,strict=True):
            check_report(row,ref,1e-8)
    print(f'Checked {limit*32:,} small cases.')


def samples(path):
    rows = read(path)
    for r,ref,base in zip(rows,read(ROOT/'fold_odd.csv'),read(ROOT/'fold-scan.csv'),strict=True):
        check_report(r,ref,1e-4)
        assert all(r[k]==base[k] for k in ('m','n','D'))
        m,n,D,L,J = (int(r[k]) for k in ('m','n','D','L','J'))
        assert L==1+int(log(m)) and J==n//(D+1)
        assert int(r['retained_powers']) == sum(
            j>L and j%2 and x>0 for j,x in enumerate(mangoldt(J)))
        H = 2*D+1
        a,b,area,raw,early,even,kept = (float(r[k]) for k in
                                      ('a','b','odd_area','all_rows','early','even_after_L','kept'))
        assert abs(raw-early-even-kept) < 1e-7
        assert abs(raw-float(base['odd'])-area+a*logs(n,H)+b*logs(n,3*H)) < 1e-4
        assert abs(float(r['residual'])) < 1e-4
        r['odd'] = base['odd']
    print('Combined readings at y and V, with weights 2 and −1')
    for m,group in groupby(rows,lambda r:int(r['m'])):
        ys = list(group)
        assert len(ys)<=2 and int(ys[0]['n'])>=int(ys[-1]['n'])
        assert all(ys[0][k]==ys[-1][k] for k in ('D','L','a','b'))
        print(f'm={m:,}   ' + '   '.join(f'{k}={2*float(ys[0][k])-float(ys[-1][k]):,.3f}'
                                         for k in ('odd','all_rows','early','even_after_L','kept')))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scan',nargs='?',type=Path,default=ROOT/'fold_odd.csv')
    parser.add_argument('--scanner',type=Path,help='also test a compiled fold_odd.cpp on small inputs')
    args = parser.parse_args()
    small_checks(args.scanner)
    samples(args.scan)
