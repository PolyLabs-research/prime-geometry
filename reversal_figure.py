"""Plot the cost of the last step, with one absolute value per band."""

from math import log
from pathlib import Path

from figures import BLUE, GOLD, CORAL, INK, MUTED, PAPER, Figure
from mix_checks import UNIT, load


def draw():
    table = load(Path(__file__).with_name('reversal-examples.csv'))
    scans = [[row for row in table if row['m'] == m] for m in sorted({r['m'] for r in table})]
    assert len(scans) == 2
    title = 'Which rows matter at the first reversal?'
    desc = ('In the last step, rows above m account for 91.7% and 92.2% of the absolute '
            'band totals. The signed sums are much smaller. Each range in the lower chart '
            'doubles the boundary index, starting at Qe.')
    fig = Figure(652, title, desc)
    fig.label(36, 54, title, 36, bold=True)
    fig.label(36, 92, 'Take the last step alone. Sum within each quotient band, then take its absolute value.',
              21, MUTED)
    left, right = 285, 960
    fig.label(36, 149, 'Square root m', 20, MUTED)
    fig.label(left, 149, 'Share of the absolute band totals', 20, MUTED)
    fig.line(36, 164, 965, 164)
    for i, scan in enumerate(scans):
        small, total = scan[-2:]
        assert (small['bin'], total['bin']) == (-2, -1)
        ratio = small['last_abs_hi']/total['last_abs_hi']
        assert 0.07 < ratio < 0.09
        y = 211+76*i
        fig.label(36, y+8, f'{total["m"]:,}', 25, INK, bold=True, mono=True)
        cut = round(right-(right-left)*ratio, 2)
        fig.line(left, y, cut, y, BLUE, 46)
        fig.line(cut, y, right, y, CORAL, 46)
        fig.label(left+18, y+8, f'Rows above m    {1-ratio:.1%}', 23, PAPER, bold=True)
        fig.label(cut-15, y+7, 'Rows through m  →', 19, PAPER, 'end', True)
        fig.label((cut+right)/2, y+7, f'{ratio:.1%}', 18, PAPER, 'middle', True)
    fig.line(36, 340, 965, 340)
    fig.label(36, 382, 'Where the cost accumulates', 26, bold=True)
    fig.label(36, 416, 'Each pair of bars doubles the boundary index, starting at Qe. Heights use % of m log² m.',
              20, MUTED)
    for mark in (0, 1, 2):
        y = 562-47*mark
        fig.line(83, y, 964, y)
        fig.label(68, y+6, f'{mark}%', 16, MUTED, 'end', mono=True)
    for i, scan in enumerate(scans):
        m = scan[0]['m']
        scale = UNIT*m*log(m)**2/100
        values = [r['last_abs_hi']/scale for r in scan[:-2]]
        # Sum the far end rather than omit it.
        bars = values[:14] + [sum(values[14:])]
        colour = BLUE if i == 0 else GOLD
        for k, value in enumerate(bars):
            x = 110+59*k
            xp = x-10+20*i
            fig.line(xp, 562, xp, round(562-47*value, 2), colour, 17)
            if i == 0:
                fig.label(x, 586, k if k < 14 else '14+', 16, MUTED, 'middle', mono=True)
        x = 295+305*i
        fig.line(x, 620, x+22, 620, colour, 14)
        fig.label(x+34, 627, f'm = {m:,}', 18, colour, mono=True)
    fig.label(36, 627, 'Boundary ranges', 18, MUTED)
    fig.save('reversal-rows.svg')


if __name__ == '__main__':
    draw()
