"""Draw the original and shifted row intervals from shift-examples.csv."""

import csv
from math import fsum, log
from pathlib import Path

from figures import BLUE, CORAL, GOLD, INK, MUTED, Figure
from first_checks import primes_through
from interval_overlap import depth, row_weights


def draw():
    m = 131072
    with Path(__file__).with_name('shift-examples.csv').open() as stream:
        groups = [(int(r['a']), int(r['r'])+1, int(r['original_limit']),
                   int(r['shifted_limit']), int(r['last']))
                  for r in csv.DictReader(stream) if int(r['m']) == m]
    assert [q for q, *_ in groups] == [180, 360, 720, 1440]
    product = groups[0][0]*groups[0][1]
    cap = m*m//product
    intervals = []
    for q, factor, top, limit, last in groups:
        assert q*factor == product and last == limit == cap
        assert top == m*m//q
        intervals.append((q, factor, m*m//(2*q), top))

    title = 'Four early groups share one shifted limit'
    desc = ' '.join(f'For Q = {q:,} and R + 1 = {factor}, the original rows run '
                    f'from {low+1:,} to {high:,}.' for q, factor, low, high in intervals)
    fig = Figure(508, title, f'At m = {m:,}, each shifted sum uses only rows up to '
                 f'{cap:,}. {desc} Each product Q times (R + 1) equals {product:,}.')
    fig.label(36, 53, title, 35, bold=True)
    fig.label(36, 91, f'At m = {m:,}, the original groups cover consecutive rows. '
              'Each label gives the last row.', 20, MUTED)

    left = 222

    def x(j):
        return left + round(596*j/intervals[0][3], 2)

    fig.label(110, 144, 'Start Q', 19, MUTED, 'end')
    fig.label(189, 144, 'R + 1', 19, MUTED, 'end')
    for pos, colour, text in [(left, GOLD, 'Available after shifting'), (559, BLUE, 'Original interval')]:
        fig.add('rect', x=pos, y=127, width=21, height=18, rx=2, fill=colour)
        fig.label(pos+32, 144, text, 20)
    fig.line(36, 163, 964, 163)
    fig.line(left, 178, left, 384)
    fig.line(x(cap), 178, x(cap), 397, GOLD, 2, stroke_dasharray='4 5')
    for i, (q, factor, low, high) in enumerate(intervals):
        y = 197+55*i
        fig.label(110, y+7, f'{q:,}', 21, INK, 'end', True, True)
        fig.label(189, y+7, factor, 21, MUTED, 'end', mono=True)
        fig.line(left, y, x(cap), y, GOLD, 24)
        fig.line(x(low), y, x(high), y, BLUE, 24)
        if i+1 < len(intervals):
            fig.line(x(low), y+12, x(low), y+43, MUTED, 1.5, stroke_dasharray='4 4')
        fig.label(x(high)+13, y+7, f'{high:,}', 21, BLUE, mono=True)
    fig.label(x(cap), 421, f'{cap:,}', 23, GOLD, 'middle', True, True)
    fig.line(36, 442, 964, 442)
    fig.label(36, 482, f'Each group has Q × (R + 1) = {product:,}.', 22)
    fig.label(964, 482, f'⌊{m:,}² / {product:,}⌋ = {cap:,}', 23, GOLD, 'end', True, True)
    fig.save('shift-window.svg')


def front_band():
    """Show why combining copies still leaves distinct rows to sum with signs."""
    with Path(__file__).with_name('shift-examples.csv').open() as stream:
        first = next(csv.DictReader(stream))
    m, q, k, r = (int(first[key]) for key in ('m', 'a', 'k', 'r'))
    _, b = depth(r, 2*r)
    d = next(i for i in range(r+1, 2*r+1) if b[i])
    t = q*d
    weight = -b[d]*row_weights(k, 2*q)[q]
    n = m*m
    low, high = n//(t+1)+1, n//t
    assert (m, q, r, d, weight, low, high) == (2766, 120, 2, 3, 4, 21194, 21252)
    primes = {p for p in primes_through(high) if p >= low}
    steps = [weight*((log(j) if j in primes else 0)-1) for j in range(low, high+1)]
    signed = fsum(steps)
    unsigned = fsum(map(abs, steps))
    assert (len(primes), len(steps)) == (4, 59)
    title = 'The first surviving copy has a band to itself'
    fig = Figure(530, title,
                 f'At m = {m:,} and Q = {q}, only the copy with d = {d} reaches quotient {t}. '
                 f'Rows {low:,} through {high:,} all have weight {weight}. The four primes '
                 f'give positive terms. The other 55 rows each contribute −4. The signed sum '
                 f'is {signed:.2f} and the absolute row cost is {unsigned:.2f}.')
    fig.label(36, 52, title, 35, bold=True)
    fig.label(36, 88, f'At m = {m:,} the first copy starts at quotient {t}. The next one starts at {q*(d+1)}.',
              22, MUTED)
    left, right = 82, 938
    for i, label in enumerate([t, (d+1)*q, (d+2)*q, (d+3)*q]):
        x = left+(right-left)*i/3
        if i < 3:
            fig.line(x, 148, x+(right-left)/3, 148, GOLD if not i else BLUE, 32)
            fig.label(x+(right-left)/6, 155, ('1 copy', '2 copies', '3 copies')[i],
                      19, '#0c171e', 'middle', bold=True)
        fig.label(x, 125, label, 18, INK, 'middle', mono=True)
    for i in range(4):
        x = left+(right-left)*i/3
        fig.line(x, 131, x, 170, INK, 2)
    fig.line(left, 171, left, 203, GOLD, 2)
    fig.label(left+14, 205, f'Quotient {t} covers {len(steps)} rows, all with weight +{weight}.', 23,
              GOLD, bold=True)
    zero = 367
    for i, value in enumerate(steps):
        x = left + (right-left)*i/(len(steps)-1)
        fig.line(x, zero, x, zero-3.25*value, BLUE if value > 0 else CORAL, 10)
        if value > 0:
            fig.label(x, 238, f'{low+i:,}', 18, BLUE, 'middle', mono=True)
    fig.line(left-7, zero, right+7, zero, INK)
    fig.label(left-18, zero+6, '0', 17, MUTED, 'end')
    fig.label(left-18, zero+23, '−4', 17, CORAL, 'end')
    fig.label(left, 412, f'{low:,}', 18, MUTED, 'middle', mono=True)
    fig.label(right, 412, f'{high:,}', 18, MUTED, 'middle', mono=True)
    fig.label(500, 412, '4 prime rows above zero, 55 other rows below', 20, MUTED, 'middle')
    fig.line(36, 438, 964, 438)
    fig.label(36, 475, 'Sum with signs', 21)
    fig.label(36, 510, f'−{abs(signed):.2f}', 29, GOLD, bold=True, mono=True)
    fig.label(542, 475, 'Sum of absolute values', 21)
    fig.label(542, 510, f'{unsigned:.2f}', 29, CORAL, bold=True, mono=True)
    fig.save('shift-first-band.svg')


if __name__ == '__main__':
    draw()
    front_band()
