"""Check two corrected blocks, test adjacent grouping, and draw the largest sample."""

import argparse
import csv
import io
import subprocess
from itertools import accumulate, groupby, zip_longest
from math import fsum, lgamma, log, log2
from pathlib import Path

from divisor_periods import primes_through
from figures import BLUE, GOLD, INK, MUTED, Figure

ROOT = Path(__file__).parent
OFFSET = 1.5772156649015329  # 1 + Euler's constant


def mangoldt(J):
    lam = [0.]*(J+1)
    for p in primes_through(J):
        j = p
        while j <= J:
            lam[j] = log(p)
            j *= p
    return lam


def corrected(c, q, alpha, beta):
    return c - alpha*q - beta*(q % 2)


def cost(rows, width):
    return fsum(abs(fsum(rows[i:i+width])) for i in range(0, len(rows), width))


def check(n, D, prefix, alpha, beta, area, tail, tol):
    h = D+1
    J = n//h
    lam = mangoldt(J)
    assert list(prefix) == [1] + [j for j in range(2, J+1) if lam[j]]
    raw = [lam[j]*prefix.get(j, 0) for j in range(1, J+1)]
    rows = [lam[j]*corrected(prefix.get(j, 0), J//j, alpha, beta) for j in range(1, J+1)]
    assert abs(fsum(raw)-area-tail) < tol
    assert abs(alpha+beta) + 2*abs(beta) <= 32*h
    assert all(abs(corrected(v,J//j,alpha,beta)) <= 33*h for j,v in prefix.items())
    if n >= 2*h:
        assert abs(fsum(rows)-tail) <= 131*h*(1+log(n))

    def strip(d):
        q = n//d
        return n/d * fsum(1/i for i in range(1, q+1)) - OFFSET*q

    def block(d):
        return lgamma(n//d+1) - strip(d)

    adjusted = area - alpha*strip(h) - beta*(strip(h)-2*strip(2*h))
    restore = alpha*block(h) + beta*(block(h)-2*block(2*h))
    assert abs(fsum(rows)-adjusted+restore-tail) < tol

    # Only powers of two can save anything when groups are adjacent pairs.
    powers = [2**a for a in range(1, J.bit_length())]
    assert cost(rows, 1) - cost(rows, 2) <= 2*fsum(abs(rows[j-1]) for j in powers) + tol
    return rows, adjusted, restore


def small_checks(scanner):
    """Brute-force Möbius values, divisor counts and psi for all small cutoffs."""
    limit = 192
    mu = [0, 1]
    for k in range(2, limit+1):
        mu.append(-sum(mu[d] for d in range(1, k) if k%d == 0))
    psi = list(accumulate(mangoldt(limit)))
    expected = []
    inputs = ['m,n,D,rows,']
    for D in range(1, 33):
        h = D+1
        alpha = h*fsum(mu[d]/d for d in range(1, h))
        beta = h*(fsum(mu[d]/d*log(h/d) for d in range(1, h))-1)/log(2)
        c = [sum(mu[d] for d in range(1, h) if k%d == 0) if k>D else 0
             for k in range(limit+1)]
        C = list(accumulate(c))
        for k in range(h,2*h):
            assert c[k] == -mu[k]
            assert abs(corrected(C[k],k//h,alpha,beta) +
                       sum(mu[h:k+1]) + alpha+beta) < 1e-10
        for n in range(1, limit+1):
            J = n//h
            indices = [1] + [j for j in range(2, J+1) if psi[j] != psi[j-1]]
            prefix = {j:C[n//j] for j in indices}
            area = fsum(c[k]*(n/k-OFFSET) for k in range(h, n+1))
            tail = fsum(c[k]*(psi[n//k]-n/k+OFFSET) for k in range(h, n+1))
            rows, adjusted, _ = check(n, D, prefix, alpha, beta, area, tail, 1e-9)
            # Directly change the individual weights of all multiples.
            coeff = {k:c[k]-(alpha+beta)*(k%h == 0)+2*beta*(k%(2*h) == 0)
                     for k in range(h, n+1)}
            assert abs(fsum(v*(n/k-OFFSET) for k,v in coeff.items()) - adjusted) < 1e-9
            assert abs(fsum(v*psi[n//k] for k,v in coeff.items()) - fsum(rows)) < 1e-9
            if scanner:
                inputs.append(f'0,{n},{D},{J},')
                expected.extend((n, j, v, alpha, beta) for j,v in prefix.items())
    if scanner:
        output = subprocess.run([scanner.resolve()], input='\n'.join(inputs)+'\n', text=True,
                                check=True, capture_output=True).stdout
        for r,(n,j,v,a,b) in zip(csv.DictReader(io.StringIO(output)), expected, strict=True):
            assert [int(r[k]) for k in ('n','j','prefix')] == [n,j,v]
            if j==1:
                assert abs(float(r['alpha'])-a) < 1e-10 and abs(float(r['beta'])-b) < 1e-10
    print(f'Checked 1 ≤ D ≤ 32 and 1 ≤ n ≤ {limit}.')


def read(path):
    with path.open() as src:
        return list(csv.DictReader(src))


def signed(x):
    return f'{x:+,.0f}'.replace('-', '−')


def diagram(n, raw, area, rows, adjusted, restore):
    J = len(rows)
    widths = [2**i for i in range(J.bit_length())] + [J]
    costs = {w:cost(rows,w) for w in widths}
    f = Figure(648, 'How much do neighbouring rows cancel?',
               f'At n = {n:,}, the two corrections reduce the area from {area:,.0f} to '
               f'{adjusted:,.0f}. Pairing adjacent weighted rows saves only '
               f'{costs[1]-costs[2]:,.0f} out of {costs[1]:,.0f}.')
    f.label(40, 53, 'How much do neighbouring rows cancel?', 35, bold=True)
    f.label(40, 89, f'One endpoint at n = {n:,}     ·     {J:,} rows', 22, MUTED)
    f.line(40, 113, 960, 113)
    for x,heading,a,b in [(40,'Weighted sum',raw,fsum(rows)),(535,'Area',area,adjusted)]:
        f.label(x, 151, heading, 21, INK, bold=True)
        f.label(x, 188, signed(a), 25, MUTED, mono=True)
        f.label(x+188, 188, '→', 28, INK)
        f.label(x+236, 188, signed(b), 25, BLUE, mono=True)
    f.line(40, 214, 960, 214)
    f.label(40, 254, 'Sum of magnitudes after the two corrections', 24, bold=True)
    f.label(40, 287, 'Start at row 1 and add the signed rows within each group before taking its magnitude.', 20, MUTED)
    x = lambda w: round(95 + 826*log2(w)/log2(J), 2)
    y = lambda c: round(500 - 170*c/6e6, 2)
    for tick in range(0, 7, 2):
        f.line(95, y(tick*1e6), 921, y(tick*1e6))
        f.label(77, y(tick*1e6)+6, f'{tick}M' if tick else '0', 18, MUTED, 'end', mono=True)
    for w in (1,2,8,32,128,512,2048,J):
        f.label(x(w), 530, f'{w:,}', 17, MUTED, 'middle', mono=True)
    for a,b in zip(widths, widths[1:]):
        f.line(x(a), y(costs[a]), x(b), y(costs[b]), BLUE, 3.5)
    for w in widths:
        f.dot(x(w), y(costs[w]), 5.5, GOLD if w in (1,2) else BLUE)
    f.label(126, 394, f'Pairs save only {costs[1]-costs[2]:,.0f}', 22, GOLD, bold=True)
    f.label(126, 422, f'out of {costs[1]:,.0f}', 21, MUTED)
    f.label(920, 448, f'{costs[J]:,.0f}', 20, BLUE, 'end', bold=True)
    f.label(502, 563, 'Rows per group', 20, INK, 'middle')
    f.line(40, 582, 960, 582)
    f.label(40, 620, 'Restoring the two blocks gives', 20, MUTED)
    f.label(960, 620, f'{signed(fsum(rows))} − {adjusted:,.0f} + {restore:,.0f} = '
            f'{signed(fsum(rows)-adjusted+restore)}', 22, INK, 'end', mono=True, bold=True)
    f.save('row-cancellation.svg')


def samples(path):
    source = read(ROOT/'direct-scan.csv')
    data = read(path)
    reference = read(ROOT/'row-scan.csv')
    for row, saved in zip(data, reference, strict=True):
        for k in ('n','j','prefix'):
            assert row[k] == saved[k]
        for k in ('alpha','beta'):
            if row['j']=='1':
                assert abs(float(row[k])-float(saved[k])) < 1e-5
            else:
                assert row[k] == ''
    groups = groupby(data, lambda r:int(r['n']))
    largest = max(int(r['n']) for r in source)
    endpoints = {}
    for original,(n,group) in zip(source, groups, strict=True):
        assert n == int(original['n'])
        D,J = int(original['D']),int(original['rows'])
        assert J == n//(D+1)
        records = list(group)
        alpha,beta = (float(records[0][k]) for k in ('alpha','beta'))
        prefix = {int(r['j']):int(r['prefix']) for r in records}
        assert len(prefix) == len(records)
        raw,area,tail = (float(original[k]) for k in ('prime_sum','area','tail'))
        rows,adjusted,restore = check(n,D,prefix,alpha,beta,area,tail,1e-4)
        print(f'n={n:,}  sum*={fsum(rows):,.3f}  area*={adjusted:,.3f}  '
              f'restore={restore:,.3f}  tail={tail:,.3f}')
        print('  ' + '   '.join(f'{w} rows {cost(rows,w):,.0f}' for w in (1,2,64,512,1024,J)))
        endpoints.setdefault(int(original['m']), []).append((n,rows))
        if n == largest:
            diagram(n,raw,area,rows,adjusted,restore)
    for m,samples in endpoints.items():
        (y,left),(v,right) = samples[0],samples[-1]
        assert y >= v and len(samples) == 1+(y!=v)
        paired = [2*a-b for a,b in zip_longest(left,right,fillvalue=0.)]
        L = 1+int(log(m))
        odd = [term if j>L and j%2 else 0. for j,term in enumerate(paired,1)]
        assert abs(cost(odd,1)-cost(odd,2)) < 1e-6
        # Exact minimum cost over all adaptive partitions with bounded width.
        def minimum(width):
            dp = [0.]
            for j in range(1,len(odd)+1):
                dp.append(min(dp[i]+abs(fsum(odd[i:j]))
                              for i in range(max(0,j-width),j)))
            return dp[-1]
        assert abs(minimum(2)-cost(odd,1)) < 1e-5
        print(f'm={m:,}  L={L}  full={fsum(paired):,.3f}  odd={fsum(odd):,.3f}  '
              f'active={sum(x!=0. for x in odd)}  magnitudes={cost(odd,1):,.3f}  '
              f'best up to 32={minimum(32):,.3f}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('scan', nargs='?', type=Path, default=ROOT/'row-scan.csv')
    parser.add_argument('--scanner', type=Path, help='also test a compiled row_scan.cpp on small inputs')
    args = parser.parse_args()
    small_checks(args.scanner)
    samples(args.scan)
