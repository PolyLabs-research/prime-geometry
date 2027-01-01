"""Illustrate the two kinds of cancellation in NEIGHBOURS.md."""

import csv
from itertools import accumulate, groupby
from math import fsum, log
from pathlib import Path

from divisor_periods import primes_through
from figures import BLUE, CORAL, GOLD, GRID, INK, MUTED, PAPER, Figure
from interval_overlap import row_weights

DIR = Path(__file__).parent


def read(name):
    with (DIR / name).open() as f:
        return list(csv.DictReader(f))


def bars():
    counts = {r['sample']: (int(r['opposite']), int(r['same'])) for r in read('neighbour-signs.csv')}
    fig = Figure(400, 'How often adjacent groups have opposite signs',
                 'Both groups are complete. The share with opposite signs is 60.1% for two '
                 'early groups, 55.8% across the cutoff, and 52.1% for two late groups.')
    fig.label(38, 52, 'Do neighbouring groups cancel?', 34, bold=True)
    fig.label(38, 91, 'Among 380,263 adjacent pairs of complete groups, both outcomes occur.', 21, MUTED)
    for x, colour, text in [(273, BLUE, 'Opposite signs'), (556, CORAL, 'Same sign')]:
        fig.dot(x, 136, 7, colour)
        fig.label(x+17, 143, text, 19, INK)
    fig.label(953, 143, 'Pairs', 19, MUTED, 'end')
    for i, (key, title) in enumerate([('early-early', 'Both early'), ('early-late', 'Across cutoff'),
                                      ('late-late', 'Both late')]):
        left, right = counts[key]
        ratio = left/(left+right)
        y = 186+i*60
        fig.label(38, y+7, title, 21, INK, bold=True)
        x = 231+571*ratio
        fig.line(231, y, x, y, BLUE, 37)
        fig.line(x, y, 802, y, CORAL, 37)
        fig.label(247, y+7, f'{ratio:.1%}', 20, PAPER, bold=True, mono=True)
        fig.label(786, y+7, f'{1-ratio:.1%}', 20, PAPER, 'end', True, True)
        fig.label(953, y+7, f'{left+right:,}', 20, INK, 'end', mono=True)
    fig.line(516.5, 157, 516.5, 334, PAPER, 2)
    fig.label(38, 373, 'Each pair is counted once. A sign change can leave a large remainder.', 19, MUTED)
    fig.save('neighbour-signs.svg')


def by_sign(m, a, k):
    n = m*m
    primes = set(primes_through(n//a))
    w = row_weights(k, 2*a)[a:2*a]
    sizes = [n//q-n//(q+1) for q in range(a, 2*a)]
    mass = [fsum(log(j) for j in range(n//(q+1)+1, n//q+1) if j in primes)
            for q in range(a, 2*a)]
    length = sum(sizes)
    density = [p/size for p, size in zip(mass, sizes)]
    drift = sum(weight*size for weight, size in zip(w, sizes))
    prefix = list(accumulate((weight*length-drift)*size for weight, size in zip(w, sizes)))
    assert prefix[-1] == 0
    jumps = [t*(x-y)/length for t, x, y in zip(prefix, density, density[1:])]
    runs = []
    for sign, indices in groupby(range(len(jumps)), lambda i: (prefix[i] > 0)-(prefix[i] < 0)):
        rr = list(indices)
        if sign:
            runs.append((a+rr[0], a+rr[-1], sign, fsum(jumps[i] for i in rr)))
    assert abs(fsum(t[-1] for t in runs)-fsum(jumps)) < 1e-6
    print(f'm={m}, Q={a}, {len(runs)} runs, sum of absolute run totals '
          f'{fsum(abs(t[-1]) for t in runs):.6f}, signed {fsum(jumps):.6f}')
    return jumps, runs



def peak():
    data = read('neighbour-peaks.csv')
    top = max(data, key=lambda r: int(r['peak_lo']))
    m, a, k = int(top['m']), int(top['a']), 5*int(top['level'])-1
    assert (m, a) == (602, 210) and a*a >= k*m
    jumps, runs = by_sign(m, a, k)
    assert [t[:3] for t in runs] == [(210, 308, 1), (309, 418, -1)]
    answer = fsum(jumps)
    gross = fsum(map(abs, jumps))
    ratio = abs(answer)/(m*log(m))
    assert int(top['peak_lo']) <= ratio*10**9 <= int(top['peak_hi'])
    print(f'm={m}, Q={a}, density changes {len(jumps)}, signed {answer:.6f}, absolute {gross:.6f}')
    fig = Figure(511, 'Neighbouring density differences in the largest normalized group',
                 'At m = 602 the 209 weighted differences in the group starting at 210 '
                 'add to about 3,587. Their absolute values add to about 1,168,226.')
    fig.label(38, 52, 'Inside the largest normalised reading', 34, bold=True)
    fig.label(38, 91, 'At m = 602, each line compares the prime log densities of bands q and q + 1.', 20, MUTED)
    split = 126+(runs[1][0]-a-.5)*829/(len(jumps)-1)
    fig.line(split, 116, split, 364, GOLD, 1.5, stroke_dasharray='4 5')
    for cx, (lo, hi, sign, value) in zip([(126+split)/2, (split+955)/2], runs):
        label = 'Positive' if sign > 0 else 'Negative'
        fig.label(cx, 141, f'{label} prefix   {lo}–{hi}    {value:+,.0f}', 19, GOLD, 'middle', True)
    for value in (30000, 0, -30000):
        y = 268-value/330
        fig.line(126, y, 955, y, GRID, 1.3)
        fig.label(113, y+6, f'{value:,}'.replace('-', '−'), 16, MUTED, 'end', mono=True)
    for i, v in enumerate(jumps):
        x = 126 + i*829/(len(jumps)-1)
        fig.line(x, 268, x, 268-v/330, BLUE if v > 0 else CORAL, 2.8)
    for q in (210, 250, 290, 330, 370, 418):
        x = 126+(q-a)*829/(len(jumps)-1)
        fig.label(x, 389, q, 16, MUTED, 'middle', mono=True)
    fig.label(106, 389, 'q', 17, MUTED, 'end')
    fig.line(38, 408, 961, 408)
    for x, title, value, colour in [(178, 'Absolute total', f'{gross:,.0f}', INK),
                                    (490, 'Signed total', f'{answer:+,.0f}', BLUE),
                                    (807, 'Size / (m log m)', f'{ratio:.6f}', GOLD)]:
        fig.label(x, 441, title, 18, MUTED, 'middle')
        fig.label(x, 481, value, 28, colour, 'middle', True, True)
    fig.save('neighbour-peak.svg')


if __name__ == '__main__':
    bars()
    peak()
    by_sign(16384, 1200, 49)
