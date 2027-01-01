"""Draw the two sets of square stretches in section 1 of CENTRES.md."""
from itertools import groupby

from displaced_checks import centres
from figures import BLUE, CORAL, GOLD, MUTED, PAPER, Figure
from square_core import build


def draw():
    fig = Figure(553, 'Two ways to spend 60 extra twos',
                 'Each of 60 positions has a square centre. Repeating 30, 20 and 10 '
                 'uses four centres. Repeating 20 three times uses only two of the '
                 'same centres. Their weighted scores are 320 and 360.')
    fig.label(40, 58, 'Two ways to spend 60 extra twos', 38, bold=True)
    fig.label(41, 96, 'Height 60    /    Each colour marks a different rule for the square offsets.', 21, MUTED)
    fig.line(40, 123, 960, 123)
    colours = [BLUE, '#85e2b5', GOLD, CORAL]
    centres_list = [3720, 3781, 3864, 3969]
    prices = [9, 4, 1, 0]
    fig.label(40, 165, 'Centre', 20, MUTED)
    fig.label(40, 202, 'Price per position', 20, MUTED)
    for i, (c, value) in enumerate(zip(centres_list, prices)):
        x = 300+190*i
        fig.dot(x-48, 157, 7, colours[i])
        fig.label(x+7, 165, f'{c:,}', 22, colours[i], 'middle', True, True)
        fig.label(x, 202, value, 22, colours[i], 'middle', True, True)
    fig.line(40, 229, 960, 229)
    for row, repeats in enumerate(((30, 20, 10), (20, 20, 20))):
        y = 274+114*row
        fig.label(40, y, 'Repeats of '+', '.join(map(str, repeats)), 23, bold=True)
        cs = centres(build(60, [], repeats))[:-1]
        score = sum(prices[centres_list.index(c)] for c in cs)
        assert score == [320, 360][row]
        fig.label(955, y, f'Total   {score}', 23, anchor='end', bold=True)
        x = 50
        for c, group in groupby(cs):
            size = len(list(group))
            i = centres_list.index(c)
            fig.add('rect', x=x+1, y=y+15, width=15*size-2, height=49, rx=5, fill=colours[i])
            fig.label(x+7.5*size, y+47, f'{size} × {prices[i]}', 22, PAPER, 'middle', True, True)
            x += 15*size
        assert x == 950
    fig.line(40, 484, 960, 484)
    fig.label(500, 524, 'Both lists use only the allowed centres. Their lengths on each stretch differ.',
              21, anchor='middle', bold=True)
    fig.save('centres.svg')


if __name__ == '__main__':
    draw()
