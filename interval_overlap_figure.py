"""Draw the first surviving overlaps and the shrinking window of rows."""

from math import log

from figures import BLUE, CORAL, GOLD, GRID, INK, MUTED, PAPER, Figure
from interval_overlap import deep, mask, row_weights


def weights():
    fig = Figure(508, "Three heights isolate the first comparison",
                 "For q from 3 to 20, add the weights at full and half height, "
                 "then subtract those at one third. Quotients 3 and 4 survive. "
                 "The next nonzero weight is at 12, where two original copies overlap.")
    fig.label(38, 51, "How the smaller intervals cancel", 34, bold=True)
    fig.label(38, 91, "Each column follows one row j. Its quotient q is the whole part of N / j.", 21, MUTED)
    qs = range(3, 21)

    def x(q):
        return 185+44*(q-3)

    for lo, hi, colour, text in [(3, 4, GOLD, 'First'), (5, 11, MUTED, 'Gap'),
                                 (12, 20, BLUE, 'At least two copies')]:
        fig.line(x(lo)-19, 145, x(hi)+19, 145, colour, 2.5)
        fig.label((x(lo)+x(hi))/2, 134, text, 18, colour, 'middle', True)

    for label, y, weight in [('Quotient q', 177, lambda q: q),
                             ('Full', 222, mask), ('Add half', 265, lambda q: mask(q//2)),
                             ('Subtract ⅓', 308, lambda q: -mask(q//3)),
                             ('Net weight', 367, deep), ('Copies', 418, lambda q: q//3-q//5)]:
        fig.label(38, y, label, 19, INK if y == 367 else MUTED, bold=y == 367)
        for q in qs:
            value = weight(q)
            if y in (177, 418):
                colour = MUTED if y == 177 or value < 2 else INK
                text = str(value)
            else:
                colour = BLUE if value > 0 else CORAL if value < 0 else MUTED
                text = f'{value:+}'.replace('-', '−') if value else '0'
                if y == 367 and value:
                    fig.add('rect', x=x(q)-20, y=y-26, width=40, height=36, rx=6, fill=colour)
                    colour = PAPER
            fig.label(x(q), y, text, 19, colour, 'middle', y == 367, True)
    for q in (4, 11):
        fig.line(x(q)+22, 157, x(q)+22, 427)
    fig.line(38, 328, 954, 328, GRID, 2)
    fig.line(38, 443, 954, 443)
    fig.label(38, 482, "At q = 9 the weights add to −3 + 2 + 1 = 0. Every row after the gap has j ≤ N / 12.", 20, INK)
    fig.save('interval-overlap.svg')


def window():
    m = 16384
    n = m*m
    level = 1+int(log(m))
    k = 5*level-1
    top = n//(15*level)
    w = row_weights(k, m)
    count = sum(bool(w[n//j]) for j in range(m+1, top+1))
    fig = Figure(414, "Rows needed at m = 16,384",
                 f"The first comparison lies above row {n//5:,}. The new sum uses only "
                 f"rows {m+1:,} through {top:,}. Each lies in at least {2*level} original copies.")
    fig.label(38, 52, "Where the remaining rows lie", 34, bold=True)
    fig.label(38, 90, f"At m = {m:,}, the square is {n:,}. Remove copies 2 through {k}.", 21, MUTED)
    fig.label(44, 140, 'Remaining rows', 18, BLUE, bold=True)
    fig.label(776, 140, 'First comparison', 18, GOLD, 'middle', True)

    def x(j):
        return 45+900*j/(n//3)

    fig.line(45, 170, 945, 170, GRID, 19)
    fig.line(x(n//5), 170, x(n//3), 170, GOLD, 19)
    fig.line(x(m), 170, x(top), 170, BLUE, 19)
    for j, align in [(n//5, 'middle'), (n//3, 'end')]:
        fig.label(x(j), 208, f'{j:,}', 17, MUTED, align, mono=True)
    for j, xr in [(m, 45), (top, 945)]:
        fig.line(x(j), 185, xr, 259, BLUE, 1.4, stroke_dasharray='5 5')
    fig.line(45, 282, 945, 282, BLUE, 38)
    fig.label(45, 332, f'{m+1:,}', 17, MUTED, mono=True)
    fig.label(945, 332, f'{top:,}', 17, MUTED, 'end', mono=True)
    fig.label(495, 289, f'Each row belongs to at least {2*level} original copies', 20, PAPER, 'middle', True)
    fig.label(495, 384, f'{count:,} rows have nonzero weight. That is {100*count/n:.3f}% of the full square height.',
              21, INK, 'middle')
    fig.save('interval-window.svg')


if __name__ == '__main__':
    weights()
    window()
