"""Regenerate the 8,777 example from the two cost lists and the full gcd."""
from collections import Counter
from figures import Figure, BLUE, GOLD, GRID, INK, MUTED, PAPER
from sparse import Shape, high_marks, order
from square_core import build


def draw():
    f = Shape(131, (9, 3, 2, 7, 2, 2, 4, 6, 8, 3, 3),
              (9, 8, 9, 3, 2, 6, 6, 5, 2, 5, 1, 9, 3, 10, 4))
    result = high_marks(f, 29, 127, 5).compress()
    assert (f.types, result.types) == (16, 4)
    fig = Figure(714, 'Sixteen cost types become four at budget 8,777',
                 'Regrouping the raises and repeats leaves three marked offsets and both '
                 'neighbouring multipliers unchanged. The divisor still needs five to the eighth.')
    fig.label(38, 54, 'Sixteen cost types become four', 34, bold=True)
    fig.label(39, 94, '8,777 twos   /   Height 131   /   Both lists spend 49 on raises and 82 on repeats.', 21, MUTED)
    fig.line(38, 118, 962, 118)
    fig.label(40, 159, 'Cost size', 19, MUTED)
    for a in range(1, 11):
        fig.label(218+77*(a-1), 159, a, 19, MUTED, 'middle', mono=True)
    for row, shape in enumerate((f, result)):
        raw = build(shape.k, shape.h, shape.v)
        assert raw.offsets == shape.x and sum(raw.parts) == 8777
        assert (sum(shape.h), sum(shape.v)) == (49, 82)
        assert shape.x[29] == 16484 and shape.x[127:129] == (1134, 859)
        assert shape.nearby(29) == (57, 59) and shape.score(29, 127, 5) == 8
        assert [order(raw.divisor(n), 5) for n in (407109, 94609)] == [68-row, 67-row]
        for sub, (label, costs, colour) in enumerate((('Raises', shape.h, BLUE), ('Repeats', shape.v, GOLD))):
            y = 202+sub*48+row*124
            fig.label(40, y+7, label, 21, colour, bold=True)
            for a in range(1, 11):
                x = 218+77*(a-1)
                count = Counter(costs)[a]
                fig.add('rect', x=x-32, y=y-19, width=64, height=38, rx=6, fill=colour if count else GRID)
                fig.label(x, y+7, count or '·', 21, PAPER if count else MUTED, 'middle', True, True)
    fig.line(39, 288, 955, 288)
    fig.label(43, 438, 'Each coloured cell counts copies of one cost. The three marked offsets stay fixed.', 20)
    fig.line(38, 465, 962, 465)
    for x, i, val, colour in [(147, 29, 16484, BLUE), (621, 127, 1134, GOLD), (854, 128, 859, GOLD)]:
        fig.label(x, 508, f'Index {i}', 19, MUTED, 'middle')
        fig.add('rect', x=x-104, y=525, width=208, height=56, rx=7, fill=GRID)
        fig.label(x, 562, f'{val:,}', 28, colour, 'middle', True, True)
    fig.label(384, 545, 'Two distances', 19, MUTED, 'middle')
    fig.label(384, 575, '15,350 and 15,625', 21, INK, 'middle', True)
    fig.add('rect', x=38, y=613, width=924, height=72, rx=9, fill='#15313c')
    fig.label(500, 657, 'The distances supply 2 + 6 factors of five. Neither 57 nor 59 removes one.', 22, INK, 'middle', True)
    fig.save('sparse.svg')


if __name__ == '__main__':
    draw()
