"""Draw the budget-54 winners from the checked cost and width data."""
from figures import Figure, BLUE, GOLD, GRID, INK, MUTED, PAPER
from sparse_checks import original
from winner_checks import A, D, certificate_rows


def draw():
    fig = Figure(680, 'Four types keep 298 of 300 winners',
                 'Each dot is a candidate with a verified winning width at budget 54. '
                 'The two gold dots win with divisors 12 at 149 pairs and 32 at 256 pairs. '
                 'Keeping four types would give 16 and 48 respectively.')
    fig.label(40, 58, 'All 300 can win. Four types keep 298.', 36, bold=True)
    fig.label(41, 98, '54 twos   /   Staircase of height 9   /   9 units to spend on raises and repeats', 21, MUTED)
    fig.line(40, 122, 960, 122)
    cases = sorted(certificate_rows(), key=lambda row: original(row[0]).types)
    assert len(cases) == 300 and {f for f, *_ in cases[-2:]} == {A, D}
    for index, (f, n, d, e) in enumerate(cases):
        kept = original(f).types <= 4
        assert kept == (index < 298) and d == f.divisor(n) < e
        x, y = 51+index % 30*18, 154+index//30*18
        fig.dot(x, y, 5.7 if kept else 7, BLUE if kept else GOLD)
    fig.line(613, 150, 613, 321)
    fig.label(648, 171, 'One dot per candidate', 23, bold=True)
    fig.dot(656, 212, 6, BLUE)
    fig.label(676, 219, '298 use up to four types', 21, BLUE)
    fig.dot(656, 251, 7, GOLD)
    fig.label(676, 258, '2 need a fifth type', 21, GOLD)
    fig.label(648, 306, 'Each wins at some width.', 20, MUTED)
    fig.line(40, 350, 960, 350)
    fig.label(40, 394, 'When the two missing candidates win', 27, bold=True)
    fig.label(41, 431, 'A smaller divisor gives a larger leading coefficient.', 21, MUTED)
    for x, title in ((90, 'Pairs'), (239, 'Raises'), (393, 'Repeats'),
                     (615, 'Winning divisor'), (850, 'Four-type minimum')):
        fig.label(x, 482, title, 19, MUTED, 'middle')
    for row, (n, f) in enumerate(((149, A), (256, D))):
        y = 525+row*62
        shape = original(f)
        minimum = min(g.divisor(n) for g, *_ in cases[:-2])
        assert f.divisor(n) < minimum
        fig.label(90, y+8, n, 24, INK, 'middle', True, True)
        for x, costs in ((239, shape.h), (393, shape.v)):
            for j in range(1, 4):
                used = j in costs
                fig.add('rect', x=x+41*(j-2)-17, y=y-18, width=34, height=36,
                        rx=6, fill=GOLD if used else GRID)
                fig.label(x+41*(j-2), y+7, j if used else '·', 20,
                          PAPER if used else MUTED, 'middle', True, True)
        for x, d, colour in ((615, f.divisor(n), GOLD), (850, minimum, BLUE)):
            fig.add('rect', x=x-84, y=y-20, width=168, height=40, rx=6, fill='#18313d')
            fig.label(x, y+9, d, 26, colour, 'middle', True, True)
    fig.line(40, 622, 960, 622)
    fig.label(500, 657, 'Both formulas repeat after the same number of pairs. The longest waits differ.',
              21, INK, 'middle', True)
    fig.save('winners.svg')


if __name__ == '__main__':
    draw()
