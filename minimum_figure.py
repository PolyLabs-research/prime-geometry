"""Recreate the two diagrams for the minimum reading theorem."""
from figures import Figure, BLUE, GRID, GOLD, INK, MUTED, CORAL, PAPER
from reading_minimum import optimal, identifies
from repeat_windows import summary, windows
from square_core import build


def height():
    fig = Figure(600, 'One extra row moves the minimum in opposite directions',
                 'With 15 extra twos, going from 15 to 16 rows saves one reading for '
                 'a raise of 1 and repeat of 14. It costs an extra reading for two '
                 'raises of 5 and repeats of 2 and 3. Numbers mark optimal positions.')
    fig.label(36, 52, 'One more row, two different effects', 36, INK, bold=True)
    fig.label(36, 91, 'Keep the same 15 extra twos. Each numbered dot marks a position to read.', 21, MUTED)
    panels = [
        ([1], [14], BLUE, 'Raise 1    ·    Repeat 14', ((0, 1, 2), (1, 3)),
         'At 16 rows, position 1 alone rules out replacing both costs by a single repeat of 15.'),
        ([5, 5], [2, 3], GOLD, 'Raise 5, 5    ·    Repeat 2, 3', ((4, 12, 14), (0, 5, 13, 15)),
         'At 16 rows, a rival with raise 1 and repeats 2, 12 matches all three tests at 4, 13, 15.'),
    ]
    for p, (H, V, colour, label, solutions, note) in enumerate(panels):
        top = 120+238*p
        fig.line(36, top, 964, top)
        fig.label(36, top+42, label, 25, INK, bold=True)
        counts = [len(xs) for xs in solutions]
        fig.label(960, top+42, f'{counts[0]} → {counts[1]} readings', 25, colour, 'end', True)
        for row, (k, xs) in enumerate(zip((15, 16), solutions)):
            assert identifies(k, H, V, xs) and len(xs) == len(optimal(k, H, V))
            target = build(k, H, V).offsets
            rival = build(k, [1], [2, 12]).offsets if p else build(k, [], [15]).offsets
            probes = (4, k-3, k-1) if p else (1,)
            assert all(target[i] == rival[i] for i in probes) == (k == 15+p)
            y = top+91+58*row
            fig.label(36, y+7, f'{k} rows', 20, MUTED, bold=True)
            fig.line(177, y, 177+(k-1)*51, y, GRID, 3)
            for i in range(k):
                x = 177+51*i
                if i in xs:
                    fig.dot(x, y, 20, colour)
                    fig.label(x, y+7, i, 19, PAPER, 'middle', True, True)
                else:
                    fig.dot(x, y, 6, GRID)
        fig.label(36, top+207, note, 20, MUTED)
    fig.save('reading-height.svg')


def intervals():
    V = [3, 4, 8, 8, 9, 10]
    blocks = list(windows(V))
    assert summary(V) == (5, [1, 3, 5, 8, 9], 12)
    fig = Figure(415, 'Five disjoint intervals identify six repeats',
                 'With a repeat total of 42 take any cap from each group. Caps 1 or 2, '
                 '3 or 4, 5 through 7, 8 alone and 9 alone give twelve optimal sets.')
    fig.label(36, 52, 'Five readings identify six repeats', 36, INK, bold=True)
    fig.label(36, 94, 'The repeat total is fixed at 42. Choose one cap in each coloured interval.', 21, MUTED)
    fig.line(36, 121, 964, 121)
    fig.label(36, 179, 'Repeats', 19, MUTED)
    fig.label(36, 264, 'Cap', 19, MUTED)
    def x(j):
        return 128+79*j

    for j in range(1, 11):
        for n in range(V.count(j)):
            fig.dot(x(j), 184-24*n, 9, INK)
        fig.line(x(j), 202, x(j), 223)
    for (a,b), label, colour in zip(blocks, ['gap', 'pair', 'gap', 'tie', 'run'],
                                     [BLUE, GOLD, BLUE, CORAL, GOLD]):
        fig.add('rect', x=x(a)-35, y=228, width=x(b)-x(a)+70, height=57, rx=13,
                fill=colour, fill_opacity=0.15, stroke=colour, stroke_width=2)
        fig.label((x(a)+x(b))/2, 316, label, 18, colour, 'middle', True)
    for j in range(1, 11):
        fig.label(x(j), 264, j, 22, INK if j < 10 else MUTED, 'middle', True, True)
    fig.line(36, 342, 964, 342)
    fig.label(36, 385, '2 × 2 × 3 × 1 × 1 = 12 optimal choices', 24, INK, bold=True)
    fig.label(964, 384, 'Read cap j at position k − j.', 19, MUTED, 'end')
    fig.save('repeat-windows.svg')


if __name__ == '__main__':
    height()
    intervals()
