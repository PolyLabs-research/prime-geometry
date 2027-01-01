"""Render the cutoff counterexample and check both examples with the full gcd."""
from figures import Figure, INK, GRID, MUTED, BLUE, GOLD, PAPER, CORAL
from half_checks import exponent, valuation
from square_core import build, longest_run


def verify(k, h, v, p, e, i, j, length, expected):
    f = build(k, h, v)
    x = f.offsets
    assert len(longest_run(x)) == length
    assert sum(f.parts) == (44404 if k == 297 else 293445)
    widths = [x[i]+p**a for a in (e-2, e-1, e)]
    assert all(n > x[0] for n in widths)
    assert [valuation(f.divisor(n), p) for n in widths] == expected
    assert [exponent(x, f.gaps, n, p) for n in widths] == expected
    assert f.gaps[i-1:i+1] == (1, 1) and f.gaps[j] == 1
    assert valuation(x[j]-x[i], p)+valuation(x[j+1]-x[i], p) == e
    assert x[i-1]-x[i] == (541 if k == 297 else (1397 if length == 382 else 1395))
    print(f'{sum(f.parts):,}  h={h}  v={v}  run={length}  widths={widths}  v{p}={expected}')
    return x


def draw():
    lost = verify(297, [125], [26], 3, 15, 271, 121, 147, [299, 300, 301])
    kept = verify(297, [125, 1, 1], [24], 3, 15, 271, 121, 149, [278, 279, 279])
    a = verify(765, [382], [68], 5, 12, 698, 312, 382, [383, 384, 385])
    b = verify(765, [383], [67], 5, 12, 698, 312, 383, [381, 382, 382])
    assert (a[312], a[313], a[698]) == (b[312], b[313], b[698]) == (488780, 488155, 98155)
    fig = Figure(692, 'The first loss at 44,404 twos',
                 'A run of 147 falls two positions short. Both rows have distances '
                 '59,049 and 58,806. The right gap changes from 545 to 543, '
                 'which contributes one factor of three to the saving at index 271.')
    fig.label(38, 53, 'Two positions short of the cutoff', 35, bold=True)
    fig.label(40, 93, '44,404 twos   /   298 offsets   /   A candidate needs 149 consecutive squares.', 21, MUTED)
    fig.line(38, 118, 962, 118)
    fig.label(39, 155, 'Longest run', 21, bold=True)
    left = 223
    stop = left+4*149
    fig.line(stop, 162, stop, 276, MUTED, 1.5, stroke_dasharray='4 4')
    for y, length, colour, name in [(187, 147, CORAL, 'Discarded'), (247, 149, BLUE, 'Retained')]:
        fig.label(39, y+7, name, 22, colour, bold=True)
        fig.add('rect', x=left, y=y-17, width=4*length, height=34, fill=colour, rx=4)
        fig.label(left+15, y+7, f'Indices 125 to {124+length}', 18, PAPER, bold=True)
        fig.label(stop+17, y+7, f'{length} / 149', 20, colour, mono=True)
    fig.line(38, 295, 962, 295)
    fig.label(39, 337, 'The same two distances, a different neighbour', 25, bold=True)
    for x, label in [(142, 'Index 121'), (324, '122'), (619, '271'), (866, '272')]:
        fig.label(x, 382, label, 19, MUTED, 'middle')
    for y, row, colour in [(424, lost, CORAL), (493, kept, BLUE)]:
        assert row[121]-row[271] == 59049 and row[122]-row[271] == 58806
        for x, i in [(142, 121), (324, 122), (619, 271), (866, 272)]:
            fig.add('rect', x=x-78, y=y-22, width=156, height=44, rx=6, fill=GRID)
            fig.label(x, y+8, f'{row[i]:,}', 24, GOLD if i < 271 else colour, 'middle', True, True)
        fig.label(432, y+5, '· · ·', 25, MUTED, 'middle')
        fig.label(742, y+6, f'−{row[271]-row[272]}', 20, colour, 'middle', True, True)
    fig.add('rect', x=36, y=548, width=928, height=115, rx=10, fill='#15313c')
    fig.label(57, 591, 'The pair saves 10 + 5 factors of three in both rows.', 23, GOLD, bold=True)
    fig.label(57, 631, '543 is divisible by three. That extra saving cuts the required power from 3¹⁵ to 3¹⁴.', 20)
    fig.save('cutoff.svg')


if __name__ == '__main__':
    draw()
