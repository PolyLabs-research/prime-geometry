"""Draw the first three-type failure using exact cost lists and step data."""
from collections import Counter
from figures import Figure, BLUE, GOLD, CORAL, GRID, INK, MUTED, PAPER
from sparse import Shape
from three_types import example


def draw():
    fig = Figure(620, 'The extra unit at 2,993 twos',
                 'At 2,992 three repeat sizes give twelve factors of three. '
                 'At 2,993 a larger repeat changes 121 to 123 and costs a factor. '
                 'A unit raise keeps 121 but introduces a fourth type.')
    fig.label(40, 54, 'Where can the extra unit go?', 35, bold=True)
    fig.label(40, 95, 'All three lists give the same offsets at positions 61, 75 and 76.', 23, MUTED)
    for x, value in zip((166, 500, 834), (2187, 243, 0)):
        fig.add('rect', x=x-106, y=120, width=212, height=64, rx=9, fill='#163540')
        fig.label(x, 162, f'{value:,}', 31, INK, 'middle', True, True)
    fig.label(333, 160, '− 1,944', 22, MUTED, 'middle', True, True)
    fig.label(667, 160, '− 243', 22, MUTED, 'middle', True, True)
    fig.line(40, 215, 960, 215)
    for x, title in ((96, 'Budget'), (360, 'Repeats'), (612, 'Raise'),
                     (755, 'Left step at 61'), (909, 'Score')):
        fig.label(x, 258, title, 19, MUTED, 'middle')
    four = example(67, False)
    for row, f in enumerate((Shape(76, (), four.v), example(67, True), four)):
        y = 314+row*74
        assert (f.x[61], f.x[75], f.x[76]) == (2187, 243, 0)
        assert f.nearby(61)[1] == 125 and f.types == 3+(row == 2)
        score = f.score(61, 75, 3)
        assert score == 12-(row == 1)
        fig.label(96, y+8, f'{2926+f.r:,}', 24, INK, 'middle', True, True)
        for x, (d, n) in zip((213, 360, 507), sorted(Counter(f.v).items())):
            colour = CORAL if row == 1 and d == 16 else GOLD
            fig.add('rect', x=x-63, y=y-23, width=126, height=46, rx=7, fill=colour)
            fig.label(x, y+8, f'{n} × {d}', 21, PAPER, 'middle', True, True)
        fig.add('rect', x=583, y=y-23, width=59, height=46, rx=7, fill=BLUE if f.h else GRID)
        fig.label(612, y+8, '1' if f.h else '–', 23, PAPER if f.h else MUTED, 'middle', True)
        colour = CORAL if score == 11 else BLUE
        fig.label(755, y+8, f.nearby(61)[0], 26, colour, 'middle', True, True)
        fig.label(909, y+8, score, 26, colour, 'middle', True, True)
    fig.line(40, 505, 960, 505)
    fig.label(40, 548, 'Changing 15 to 16 makes the left step divisible by three. The score falls by one.', 21)
    fig.label(40, 585, 'A unit raise keeps all twelve factors. It also introduces a fourth cost type.', 21, BLUE, bold=True)
    fig.save('types.svg')


if __name__ == '__main__':
    draw()
