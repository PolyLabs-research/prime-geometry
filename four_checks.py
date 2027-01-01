"""Replay the numerical bounds in FOUR.md and FOUR_BASE.md with integers."""
from math import isqrt
from pathlib import Path

from sparse import Shape, order


def one_level():
    """Read the actual printed table. Check both completeness and valuations."""
    table = Path(__file__).with_name('FOUR.md').read_text().splitlines()
    rows = [list(map(int, line.strip('|').split('|'))) for line in table
            if line.startswith(('| 3 |', '| 5 |', '| 7 |'))]
    bands = []
    for p in (3, 5, 7):
        for F in range(1, 30):
            P = p**F
            k = max(77, isqrt((p-1)*P))
            if k >= 2700:
                break
            if k*k < p*P:
                bands.append([p, F, k])
    assert bands == [row[:3] for row in rows]
    for p, F, k, a, i, j, m, n in rows:
        assert 1 <= i < a <= min(j, (k+3)//4) and j < k
        assert (2*i-1)*(2*i+1) % p and (2*j+1) % p == 0
        assert [order(b*b-i*i+2*a-1, p) for b in (j, j+1)] == [m, n]
        assert m+n >= F+1
        f = Shape(k, (a,)+(1,)*(k//4+1-a), ())
        assert f.score(i, j, p) == m+n
        assert sum((x-f.x[i]) % (p**F) == 0 for x in f.x) < p
    print(len(bands), 'bands for the extra power')


def limit(p, u):
    """Maximum surplus below the short raise."""
    P = p*u*u
    j = isqrt(P)+1
    B = j*j-P
    i = isqrt(B+2)+2
    i += int((i*i-B) % 2 == 0)
    a = (i*i+1-B)//2
    assert i < a <= j and 2*a-1 == i*i-B
    return a-1


def lower_hits():
    cases = [(5, 125, 24, 2), (7, 49, 25, 4), (7, 343, 51, 2),
             (11, 121, 61, 6), (11, 1331, 137, 2)]
    found = []
    for p, u, r, count in cases:
        R = u*u
        k = (p+1)*u//2-1
        assert limit(p, u) == r
        assert r*r+2*r < R and 2*k*r-r*r+2*r < count*R
        for i in range(isqrt(p*R)+1-r, k+1):
            for D in range(1, r+1):
                m, rest = divmod(i*i+2*D, R)
                if not rest:
                    found.append((p, u, m, i, D))
    assert found == [(7, 49, 6, 120, 3)]
    assert 2*195*18-18**2+2*18 < 3*49**2
    assert [limit(p, p**4) for p in (5, 7)] == [82, 111]
    print('Possible hits below the central interval', found)


def special():
    """Check the three exceptional bands at two and three, for every surplus."""
    assert [limit(2, u) for u in (64, 128, 256)] == [27, 42, 43]
    assert [limit(3, u) for u in (81, 243)] == [45, 13]
    checked = 0
    for p, u, low, high, start in ((2, 64, 91, 95, 22), (3, 81, 141, 161, 19)):
        R, P = u*u, p*u*u
        for k in range(low, high+1):
            for r in range(start, limit(p, u)+1):
                if p == 2:
                    i, j, d = 11, 91, k-75
                elif k <= 146:
                    i, j, d = 108, 135, k-135
                else:
                    i, j, d = 44, 147, k-142
                f = Shape(k, (1,)*(r-d), (d,))
                assert d <= r and f.depth(p)[1] == P
                x, y = f.x[i], f.x[j]
                if i == 108:
                    assert x-y == R and f.penalty(i, p) == 0 < f.penalty(j, p)
                    assert x < P and y+P > f.x[0] and f.at(x, p) != f.at(y, p)
                else:
                    assert x-y == P and y < R and f.x[0]-x < R
                    for t in range(1, p):
                        z = y+t*R
                        assert f.x[k-d] < z < f.x[1] and z not in f.x
                        assert k*k+2*d-z == i*i+(p-t)*R
                        assert f.at(x, p) != f.at(z, p)
                checked += 1
    print(checked, 'small-prime witnesses checked at exact offsets')


if __name__ == '__main__':
    one_level()
    lower_hits()
    special()
