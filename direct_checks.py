"""Independent checks of the geometric runs, signed tail and selected samples."""

import argparse
import csv
from itertools import groupby
from math import ceil, isqrt, log, sqrt
from pathlib import Path

from divisor_periods import primes_through
from figures import BLUE, GOLD, GRID, INK, MUTED, Figure
from nest_class import selected
from nest_powers import higher_powers
from repeat_checks import removal

ROOT = Path(__file__).parent
A0, A1 = (27/128)**(1/3), sqrt(27/64)
B0, B1 = (81/128)**(1/3), sqrt(27/32)


def block(P):
    """Check 15L strictly between P/2 and P. All comparisons on integers."""
    assert P >= 4096 and P & (P-1) == 0
    squares = [p*p for p in primes_through(P//5+1) if p != 2]

    def survives(i):
        for s in squares:
            if s > i:
                break
            if i % s == 0:
                return False
        return True

    points = []
    previous = 0
    for L in range(P//30+1, (P-1)//15+1):
        Q = 15*L
        K = 5*L-1
        R = K**3//Q
        assert R == (Q*Q-9*Q+26)//27
        assert R+L//4 < (P//5)**2
        it = (i for i in range(R+1,R+L//4+1) if survives(i))
        d,e = next(it),next(it)
        assert R < d < e <= 2*R and Q*e <= (Q+1)*d
        I = 1 << (R.bit_length()-1)
        p = P if 4*Q < 3*P else 3*P//2
        u,A = p*I,Q*e
        assert A != u and A > previous
        assert 128*u in (P**3,2*P**3,3*P**3,6*P**3)
        if 3*Q >= 2*P and 15*Q <= 11*P:
            assert A < u
        points.append((Q,A,u))
        previous = A
    ranges = [list(g) for use,g in groupby(points,lambda t:t[1]>t[2]) if use]
    assert len(ranges) == 2
    for (lo,hi),run in zip(((A0,A1),(B0,B1)),ranges):
        assert lo*P < run[0][0] <= lo*P+24
        assert hi*P-15 < run[-1][0] < hi*P+9
    count = sum(map(len,ranges))
    limit = 2*(A1-A0+B1-B0)
    assert abs(count-limit*len(points)) < 5
    return points,count


def diagram(points, P):
    f = Figure(576,'Where does a second endpoint appear?',
               'The two endpoints coincide across most levels. The first run of distinct '
               'endpoints peaks at a limiting ratio of 1.299 and the second at 1.225.')
    f.label(38,54,'When does the extra interval disappear?',35,bold=True)
    f.label(40,92,'Each dot is one level. A point on the baseline means that both counts end together.',21,MUTED)
    x = lambda z: round(98+1700*(z-.5),2)
    y = lambda ratio: round(405-700*(ratio-1),2)
    f.add('rect',x=x(2/3),y=151,width=x(11/15)-x(2/3),height=254,fill=GRID)
    for r in (1,1.1,1.2,1.3):
        f.line(98,y(r),948,y(r),MUTED if r==1 else GRID,1)
        f.label(75,y(r)+6,f'{r:.1f}',18,MUTED,'end',mono=True)
    f.label(40,140,'Endpoint ratio before rounding',20,INK,bold=True)
    f.label(x(.7),190,'One',20,bold=True,anchor='middle')
    f.label(x(.7),215,'endpoint',20,bold=True,anchor='middle')
    for z in [.5,.6,.7,.8,.9,1]:
        f.label(x(z),441,f'{z:.1f}',18,MUTED,'middle',mono=True)
    for Q,A,u in points:
        f.dot(x(Q/P),y(max(1,A/u)),2.3,BLUE if A>u else GOLD)
    for a,b,c in [(A0,A1,128/27),(B0,B1,128/81)]:
        peak=c*b**3
        f.label(x(b)-8,y(peak)-21,f'{peak:.3f}',20,BLUE,'end',bold=True,mono=True)
        f.line(x(b),y(peak)+8,x(b),399,BLUE,1.5,stroke_dasharray='4 5')
    f.label(520,478,'Position in a block of levels     Q / P',19,MUTED,'middle')
    f.line(40,496,960,496)
    f.label(40,533,f'P = {P:,}    ·    {len(points):,} levels',22,INK,bold=True)
    f.dot(441,525,6,GOLD)
    f.label(455,533,'One endpoint',20,GOLD,bold=True)
    f.dot(666,525,6,BLUE)
    f.label(680,533,'Two distinct endpoints',20,BLUE,bold=True)
    f.save('direct-levels.svg')


def read(path):
    with path.open() as src:
        return list(csv.DictReader(src))


def check_scan(path):
    saved = read(ROOT/'direct-scan.csv')
    fresh = read(path)
    bounds = read(ROOT/'direct-endpoints.csv')
    assert len(fresh) == len(saved) == len(bounds) == 4
    power = higher_powers(int(r['n']) for r in fresh)
    old = {(row['m'],row['b']):row for row in read(ROOT/'nest-samples.csv')}
    expected = set()
    for r,s,a in zip(fresh,saved,bounds):
        m,n,b = int(a['m']),int(a['n']),int(a['b'])
        L = 1+int(log(m))
        Q,K = 15*L,5*L-1
        R = min(K**3,isqrt(K*m))//Q
        seq = (j for j in range(R+1,2*R+1) if removal(j))
        d,e = next(seq),next(seq)
        assert Q*e <= (Q+1)*d
        _,_,_,u,A,_ = selected(Q,R,d,e)
        expected.update([(m,min(u,A)),(m,A)])
        assert m*m//b == n
        assert r['m']==a['m'] and r['n']==a['n'] and r['pi']==a['primes']
        D = ceil(m/sqrt(log(m)))
        assert int(r['D'])==D and int(r['rows'])==n//(D+1)
        if m!=178490000:
            assert a==old[a['m'],a['b']]
        for k in ['m','n','pi','D','rows']:
            assert r[k]==s[k]
        for k in ['theta_error','powers','blocks','prime_sum','area','tail','residual']:
            assert abs(float(r[k])-float(s[k])) < .05
        for k,lo,hi in [('theta_error',int(a['lo']),int(a['hi'])),('powers',*power[n])]:
            assert lo/1e9-.01 <= float(r[k]) <= hi/1e9+.01
        assert abs(float(r['prime_sum'])-float(r['area'])-float(r['tail'])) < 1e-5
        assert abs(float(r['residual'])) < .05
    assert {m for m,b in expected} == {69694507,87931248,178490000}
    assert [(int(a['m']),int(a['b'])) for a in bounds] == sorted(expected)
    for m,rows in groupby(fresh,lambda r:int(r['m'])):
        data = list(rows)
        print(f'm={m:,}  rows={data[0]["rows"]}  ',end='')
        for key in ['theta_error','tail']:
            val=2*float(data[0][key])-float(data[-1][key])
            print(f'{key}={val:,.3f}  ',end='')
        print()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('scan',nargs='?',type=Path,default=ROOT/'direct-scan.csv')
    args = p.parse_args()
    check_scan(args.scan)
    for k in range(12,18):
        P=1<<k
        points,count = block(P)
        print(f'{P:7}   {count:4}/{len(points):4}  {count/len(points):.4%}   '
              f'max A/u {max(A/u for _,A,u in points):.6f}')
        if k==14:
            diagram(points,P)


if __name__=='__main__':
    main()
