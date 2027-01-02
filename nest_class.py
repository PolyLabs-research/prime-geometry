"""Check the selected class against the unmerged band formula and draw its two cases."""

from collections import Counter
from functools import lru_cache
from math import isqrt, log
from pathlib import Path

from common_checks import load
from figures import BLUE, GOLD, GRID, INK, MUTED, Figure
from interval_overlap import depth
from repeat_checks import order, removal

ROOT = Path(__file__).parent


@lru_cache(maxsize=None)
def band(q):
    # Compute the band from cumulative depth weights, without the jump formula.
    from itertools import accumulate

    k = q//3-1
    prefix = list(accumulate(depth(k, 2*k+2)[1]))
    return [3*prefix[j//4]-2*prefix[j//5]-prefix[j//3] if q <= j < 2*q else 0
            for j in range(2*q+1)]


def selected(q, r, d, e):
    assert q % 15 == 0 and r < d < e <= 2*r
    P = 1 << q.bit_length()
    I = 1 << (r.bit_length()-1)
    p = P if 4*q < 3*P else 3*P//2
    u, A = p*I, q*e
    k = order(u)
    assert 4*q < 3*p and 2*u >= A
    w = band(q)
    active = {j:w[j-1]-w[j] for j in range(q, 2*q+1)
              if order(j) >= order(p) and w[j-1] != w[j]}
    assert active == {p:3*P//8 if p == P else -7*P//16}
    # Examine every width in the class, including possible corrections.
    # Each band location j contributes its own two opposite edge terms.
    c = removal(d)*removal(q//3)
    actual = Counter({q*d:-c, A:c})
    for v in range(1 << k, 2*q*r+1, 2 << k):
        for j in range(q, 2*q):
            for x, sign in ((j,-1),(j+1,1)):
                i, rem = divmod(v, x)
                if rem == 0 and 1 <= i <= r:
                    actual[v] += sign*w[j]*removal(i)
    z = {v:a for v,a in actual.items() if a and order(v) == k}
    coeff = active[p]*I//2
    assert z == {u:coeff}
    assert 48*coeff == (9 if p == P else -7)*u
    return (p,I,k,u,A,coeff)


def checks():
    scans = []
    for row in load(ROOT/'mix-examples.csv'):
        q, r, d, e = (row[key] for key in 'arde')
        assert r == min(row['k']**3, isqrt(row['k']*row['m']))//q
        scans.append(selected(q, r, d, e))
    assert [s[4] for s in scans] == [81510,91485]
    assert all(s[:4] == (512,256,17,131072) and s[5] == 24576 for s in scans)
    previous = 0
    for level in range(30,251):
        q = 15*level
        k = 5*level-1
        r = k**3//q
        # At these levels the cubic cutoff applies. Through 2r the
        # survivors are precisely the nonzero removal weights.
        seq = (j for j in range(r+1,2*r+1) if removal(j))
        ans = selected(q, r, next(seq), next(seq))
        b = min(ans[3:5])
        assert previous <= b
        previous = b
        if level == 30:
            second = ans
    assert second == (768,4096,20,3145728,3308400,-458752)
    m = 1 << 42
    assert 1+int(log(m)) == 30 and 149**3 <= isqrt(149*m)
    V, y = m*m//second[4], m*m//second[3]
    assert (V, y) == (5846576325061681415, 6148914691236517205)
    assert 5165*V < 100000*(y-V) < 5175*V
    print('Selected widths checked in both scans and at cubic levels 30 through 250.')
    return scans[0],second


def draw():
    cases = checks()
    f = Figure(504, 'One surviving width in a class',
               'Two real examples. Above the common denominator A a single error remains. '
               'Below A twice the error at u enters with minus the error at A.')
    f.label(35,52,'One surviving width in a class',36,bold=True)
    f.label(36,91,'The common denominator A decides whether the class reads one prime error or two.',21,MUTED)
    for i,(p,I,k,u,A,c) in enumerate(cases):
        y = 139+161*i
        assert (u >= A) == (i == 0)
        f.label(36,y,('First scan' if i == 0 else 'Level 30') + f'    ·    Class {k}',22,bold=True)
        f.label(36,y+40,f'{p} × {I:,} = {u:,}',21,BLUE,mono=True)
        f.label(36,y+73,'Coefficient   '+f'{c:+,}'.replace('-','−'),19,MUTED)
        # Linear position within 80% to 170% of A, same scale in each example.
        x0, dx = 480, 444
        xa, xu = x0+dx*.2, x0+dx*(u/A-.8)
        f.line(x0,y+38,x0+dx*.9,y+38,GRID,4)
        f.line(xa,y+14,xa,y+60,GOLD,2)
        f.dot(xu,y+38,8,BLUE)
        f.label(xa,y+4,f'A = {A:,}',19,GOLD,'middle',bold=True)
        f.label(xu,y+84,f'u = {u:,}',19,BLUE,'middle',bold=True)
        f.label(36,y+111,'u ≥ A' if i == 0 else 'u < A',20,MUTED,mono=True)
        f.label(134,y+111,'x(A)' if i == 0 else '2x(u) − x(A)',21,INK,bold=True)
        f.line(36,y+129,964,y+129)
    f.label(36,471,'Here x(b) means the prime error at ⌊m² / b⌋. Each reading is multiplied by its coefficient.',20,MUTED)
    f.save('nest-class.svg')


if __name__ == '__main__':
    draw()
