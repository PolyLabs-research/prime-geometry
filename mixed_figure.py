"""Draw the two residue comparisons using the published witness at 189."""
from figures import Figure, BLUE, GOLD, MUTED, INK, PAPER
from mixed_checks import example


def draw():
    n, splits = example()
    fig = Figure(600, 'A second hit on either side of nine',
                 'At 189 twos the split 9 and 9 has one hit modulo 11 and one modulo 23. '
                 'Moving the cut left introduces a second hit modulo 23, moving it right '
                 'introduces a second hit modulo 11. The two hits are never neighbours.')
    fig.label(38, 58, 'One step either way adds a second hit', 36, bold=True)
    fig.label(40, 97, '189 twos    /    The same pair count leaves remainder 3 at 11 and 4 at 23.', 21, MUTED)
    fig.line(40, 123, 960, 123)
    fig.label(41, 167, 'Raise + repeat', 18, MUTED)
    fig.label(875, 167, 'Divisor', 18, MUTED, 'middle')
    for i in range(19):
        fig.label(202+i*30, 167, i, 15, MUTED, 'middle', mono=True)
    for row, a in enumerate([8, 9, 10]):
        f = splits[a]
        y = 218+89*row
        if a == 9:
            fig.add('rect', x=22, y=y-40, width=956, height=80, rx=8, fill='#1b3442')
        fig.label(99, y+8, f'{a} + {18-a}', 22, INK, 'middle', True, True)
        for i, x in enumerate(f.offsets):
            cx = 202+i*30
            fig.add('rect', x=cx-13, y=y-19, width=26, height=38, rx=4, fill='#2a4251')
            if (x-n) % 11 == 0:
                fig.dot(cx, y, 10, BLUE)
            if (x-n) % 23 == 0:
                fig.add('rect', x=cx-8, y=y-8, width=16, height=16, fill=GOLD,
                        transform=f'rotate(45 {cx} {y})')
        cut = 202+30*a-15
        fig.line(cut, y-29, cut, y+29, INK, 2)
        fig.label(961, y+7, f'{f.divisor(n):,}', 20, INK, 'end', True, True)
    fig.line(40, 455, 960, 455)
    fig.dot(65, 493, 10, BLUE)
    fig.label(87, 500, 'Hit modulo 11', 21, BLUE)
    fig.add('rect', x=318, y=485, width=16, height=16, fill=GOLD, transform='rotate(45 326 493)')
    fig.label(349, 500, 'Hit modulo 23', 21, GOLD)
    fig.line(609, 479, 609, 507, INK, 2)
    fig.label(627, 500, 'Change of square rule', 21)
    fig.label(500, 560, 'Two separated hits leave a factor behind. The equal split avoids both factors.',
              21, INK, 'middle', True)
    fig.save('mixed.svg')


if __name__ == '__main__':
    draw()
