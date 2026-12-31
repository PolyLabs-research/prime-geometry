"""Illustrate the two competing omissions that set the cutoff at budget 64."""

from figures import BLUE, GOLD, GRID, INK, MUTED, PAPER, Figure
from half_checks import valuation
from square_core import build, longest_run


def draw():
    f = build(10, [5], [1]*4)
    assert len(longest_run(f.offsets)) == 5
    assert f.offsets[3] == 108 and f.offsets[9:] == (27, 0)
    fig = Figure(656, 'Three offsets force a period factor of 2,187',
                 'At budget 64, the first five entries follow 117 minus consecutive squares. '
                 'The offset 108 competes with the adjacent pair 27 and 0. '
                 'At widths 2,295 and 3,024 the divisor exponents at three are 11 and 10.')
    fig.label(38, 54, 'How can a list spanning 117 need a factor of 2,187?', 32, bold=True)
    fig.label(39, 94, '64 twos   /   11 offsets   /   The first five follow the rule 117 − i².', 21, MUTED)
    fig.line(38, 119, 962, 119)
    cx = lambda i: 197 + 72*i
    for name, y in [('Index i', 158), ('Offset', 210)]:
        fig.label(39, y, name, 20, MUTED)
    for i, x in enumerate(f.offsets):
        fig.label(cx(i), 158, i, 18, MUTED, 'middle', mono=True)
        colour = BLUE if i == 3 else GOLD if i >= 9 else GRID
        fig.add('rect', x=cx(i)-32, y=176, rx=6, width=64, height=49, fill=colour)
        fig.label(cx(i), 209, x, 23, INK if colour == GRID else PAPER, 'middle', True, True)
    fig.line(cx(0)-31, 236, cx(4)+31, 236, BLUE, 3)
    fig.line(cx(9)-31, 236, cx(10)+31, 236, GOLD, 3)
    fig.label(39, 280, 'How many factors of 3 divide the width minus each offset?', 23, INK, bold=True)
    for row, n in enumerate([2295, 3024]):
        vals = [valuation(n-x, 3) for x in f.offsets]
        assert vals[3] == 7-row and vals[9:] == [4, 3]
        assert valuation(f.divisor(n), 3) == sum(vals)-7 == 11-row
        y = 326+48*row
        fig.label(39, y, f'n = {n:,}', 19, INK, mono=True)
        for i, v in enumerate(vals):
            colour = BLUE if i == 3 else GOLD if i >= 9 else INK if v else MUTED
            fig.label(cx(i), y, v, 23, colour, 'middle', bool(v), True)
    fig.line(39, 402, 960, 402)
    fig.label(39, 445, 'Omit 108', 24, BLUE, bold=True)
    fig.label(458, 445, 'Omit 27 and 0 together', 24, GOLD, bold=True)
    fig.label(39, 481, 'Saves 7 factors, then 6.', 21)
    fig.label(458, 481, 'Saves 4 + 3 = 7 at either width.', 21)
    fig.add('rect', x=36, y=514, width=928, height=112, rx=10, fill='#15313c')
    fig.label(58, 557, 'The divisor keeps 11 factors of 3 at the first width and 10 at the second.', 22, INK, bold=True)
    fig.label(58, 596, 'A shift of 729 changes the result, so the local period needs at least 3 × 729.', 21, BLUE)
    fig.save('half.svg')


if __name__ == '__main__':
    draw()
