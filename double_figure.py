"""Draw the divisor tests at height 21 for two raises and one repeat."""
from collections import Counter
from math import gcd

from figures import BLUE, CORAL, GOLD, INK, MUTED, PAPER, Figure
from square_core import build


def splits():
    """The factors 5 and 7 depend only on the pair count modulo 35."""
    for a in range(1, 11):
        for b in range(a, 21-a):
            d = 21-a-b
            divisor = build(21, [a, b], [d]).divisor(19)
            yield a, b, d, gcd(divisor, 35)


def mark(fig, x, y, factor):
    """Distinct shapes keep the four classes readable without colour."""
    if factor == 35:
        fig.add('rect', x=x-10, y=y-10, width=20, height=20, rx=4, fill='#547381')
    elif factor == 5:
        fig.dot(x, y, 10, BLUE)
    elif factor == 7:
        fig.add('rect', x=x-9, y=y-9, width=18, height=18, rx=2, fill=CORAL,
                transform=f'rotate(45 {x} {y})')
    else:
        fig.add('path', d='M0 -15 L4 -5 L15 -5 L7 2 L10 13 L0 7 L-10 13 L-7 2 L-15 -5 L-4 -5 Z',
                fill=GOLD, transform=f'translate({x} {y})')


def draw():
    cells = list(splits())
    counts = Counter(f for _, _, _, f in cells)
    assert counts == {35: 66, 5: 25, 7: 8, 1: 1}
    assert [(a, b, d) for a, b, d, f in cells if f == 1] == [(5, 11, 5)]
    fig = Figure(632, 'Only one split avoids both 5 and 7',
                 'The pair count leaves remainder 19 modulo 35. Each point gives two '
                 'raise sizes a and b, with the remaining 21 minus a minus b spent on '
                 'one repeat. Of 100 splits, 66 divisors contain both 5 and 7, 25 contain '
                 'only 5 and 8 contain only 7. Raises of 5 and 11 and a repeat of 5 '
                 'give the only divisor containing neither factor.')
    fig.label(38, 58, 'Only one split avoids both 5 and 7', 36, bold=True)
    fig.label(960, 31, 'Pair count', 17, MUTED, 'end')
    fig.label(960, 63, 'n ≡ 19 (mod 35)', 25, GOLD, 'end', True, True)
    fig.label(40, 98, 'Height 21    /    All 100 ways to spend 21 extra twos on two raises and one repeat.',
              21, MUTED)
    fig.line(40, 124, 960, 124)

    def x(b):
        return 110+30*(b-1)

    def y(a):
        return 448-31*(a-1)

    # The highlighted ticks take the reader to the unique gold star.
    fig.add('rect', x=90, y=y(5)-15, width=x(11)-75, height=30, rx=5, fill='#433a29')
    fig.add('rect', x=x(11)-15, y=y(5)-15, width=30, height=464-y(5), rx=5, fill='#433a29')
    for a in range(1, 11):
        fig.label(78, y(a)+6, a, 18, GOLD if a == 5 else MUTED, 'end', a == 5, True)
        if a > 1 and a != 5:
            fig.line(94, y(a), x(a)-17, y(a), '#253944', 1)
    for b in range(1, 20):
        fig.label(x(b), 488, b, 17, GOLD if b == 11 else MUTED, 'middle', b == 11, True)
    for a, b, _, factor in cells:
        mark(fig, x(b), y(a), factor)
    fig.label(33, 308, 'First raise a', 21, INK, 'middle', True)
    fig.root[-1].set('transform', 'rotate(-90 33 308)')
    fig.label(380, 527, 'Second raise b', 21, INK, 'middle', True)

    fig.line(686, 154, 686, 524)
    fig.label(715, 173, 'Divisor factors', 20, MUTED)
    fig.label(960, 173, 'Splits', 20, MUTED, 'end')
    for i, (factor, label) in enumerate([(35, 'Both 5 and 7'), (5, '5 only'),
                                        (7, '7 only'), (1, 'Neither')]):
        cy = 217+50*i
        mark(fig, 729, cy, factor)
        colour = GOLD if factor == 1 else INK
        fig.label(758, cy+7, label, 21, colour, bold=factor == 1)
        fig.label(960, cy+7, counts[factor], 22, colour, 'end', True, True)
    fig.line(714, 399, 960, 399)
    fig.label(715, 437, 'Repeat size', 19, MUTED)
    fig.label(715, 474, 'd = 21 − a − b', 23, INK, bold=True, mono=True)
    fig.label(715, 513, '1 ≤ a ≤ b and d ≥ 1', 19, MUTED)
    fig.line(40, 552, 960, 552)
    fig.label(500, 600, 'Raise 5 rows, raise 11 rows and repeat part 5.', 25, GOLD, 'middle', True)
    fig.save('double.svg')


if __name__ == '__main__':
    draw()
