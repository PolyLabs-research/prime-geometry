"""Show how a shifted arc can be made to miss every residue hit at one prime."""

from displaced_checks import centres
from figures import BLUE, GOLD, GRID, INK, MUTED, PAPER, Figure
from square_core import build


def draw():
    k, q, residue = 14, 17, 10
    x, y = build(k, [], [12]), build(k, [], [10, 2])
    assert sum(x.parts) == sum(y.parts) == 117
    assert centres(x) == (220,)*2+(225,)*13
    assert centres(y) == (220,)*4+(229,)*8+(256,)*3
    squares = {j*j % q for j in range(q)}
    assert (225-residue) % q == 11 and 11 not in squares
    assert (229-residue) % q == 15 and 15 in squares
    hits = [[i for i, a in enumerate(f.offsets) if (a-residue) % q == 0] for f in (x, y)]
    assert hits == [[], [6, 9]]
    assert [y.offsets[i] for i in hits[1]] == [180, 129]
    fig = Figure(624, 'A shift of one place at 117 twos',
                 'At widths congruent to 10 modulo 17, repeating 12 gives no hits. '
                 'Repeating 10 and 2 produces hits at positions 6 and 9. '
                 'Removing two neighbours always leaves one of those hits.')
    fig.label(36, 54, 'Make one square stretch miss every hit', 34, bold=True)
    fig.label(37, 91, '117 twos   /   15 offsets in each list   /   A hit leaves remainder 10 when divided by 17.', 21, MUTED)
    fig.line(37, 116, 963, 116)
    def px(i):
        return 154+55*i

    fig.label(36, 155, 'Index i', 19, MUTED)
    for i in range(k+1):
        fig.label(px(i), 155, i, 17, MUTED, 'middle', mono=True)
    for f, label, top, mark in [(x, 'Repeat 12', 179, BLUE), (y, 'Repeat 10 and 2', 313, GOLD)]:
        fig.label(37, top+25, label, 19, INK, bold=True)
        seq = centres(f)
        start = 0
        for end in range(1, k+2):
            if end <= k and seq[end] == seq[start]:
                continue
            shifted = seq[start] in (225, 229)
            col = mark if shifted else MUTED
            formula = f'{seq[start]} − (i + 1)²' if shifted else f'{seq[start]} − i²'
            if seq[start] == 256:
                formula = '256 − (i + 2)²'
            mid = (px(start)+px(end-1))/2
            fig.label(mid, top+55, formula, 18 if shifted else 16, col, 'middle', bold=shifted)
            fig.line(px(start)-24, top+65, px(end-1)+24, top+65, col, 3)
            start = end
        for i, value in enumerate(f.offsets):
            hit = (value-residue) % q == 0
            bg = GOLD if hit else ('#153843' if seq[i] == 225 else '#3b3426' if seq[i] == 229 else GRID)
            fig.add('rect', x=px(i)-25, y=top+74, width=50, height=38, rx=5, fill=bg)
            fig.label(px(i), top+100, value, 19, PAPER if hit else INK, 'middle', hit, True)
        fig.label(37, top+100, 'No hits' if f == x else 'Two hits', 19, mark, bold=True)
    fig.line(37, 452, 963, 452)
    fig.label(37, 494, '225 − 10 ≡ 11', 24, BLUE, bold=True, mono=True)
    fig.label(272, 494, 'No square leaves remainder 11 modulo 17.', 21)
    fig.label(37, 539, '229 − 10 ≡ 15', 24, GOLD, bold=True, mono=True)
    fig.label(272, 539, 'Both 7² and 10² leave remainder 15. The hits are 180 and 129.', 21)
    fig.label(37, 592, 'Omitting two neighbours always leaves a factor of 17 in the second divisor.', 22, INK, bold=True)
    fig.save('displaced.svg')



def nineteen():
    from periods import contenders
    fs = contenders(19)
    target = build(5, [], [4])
    start, shift = 39818072000957250, 166786103592108000//11
    left, right = start, start+shift
    other = min(fs, key=lambda f: f.divisor(right))
    assert other == build(5, [1], [2, 1])
    assert target == min(fs, key=lambda f: f.divisor(left))
    assert [target.divisor(w) for w in (left, right)] == [1980, 21780]
    assert [other.divisor(w) for w in (left, right)] == [2640, 2640]
    fig = Figure(548, 'Why the shifted stretch matters at 19 twos',
                 'Repeating four gives offsets 33, 32, 27, 20, 11 and 0. '
                 'The last five are 36 minus consecutive squares. This candidate '
                 'wins before the shift by one eleventh of the combined period. '
                 'Afterwards its divisor rises from 1980 to 21780 and it loses.')
    fig.label(36, 53, 'A single shifted stretch carries the extra 11', 34, bold=True)
    fig.label(37, 94, '19 twos   /   20 candidates   /   Only 5 + 4 + 4 + 3 + 2 + 1 needs a period divisible by 121.', 21, MUTED)
    fig.line(37, 118, 963, 118)
    for i, x in enumerate(target.offsets):
        mid = 112 + 155*i
        if i:
            assert x == 36-(i+1)**2
        fig.label(mid, 160, f'i = {i}', 18, MUTED, 'middle', mono=True)
        fig.add('rect', x=mid-69, y=176, width=138, height=54, rx=7, fill='#153843' if i else GRID)
        fig.label(mid, 214, x, 31, BLUE if i else INK, 'middle', True, True)
        fig.label(mid, 264, f'36 − {i+1}²' if i else 'Outside', 21, BLUE if i else MUTED, 'middle')
    fig.line(199, 282, 956, 282, BLUE, 3)
    fig.label(37, 330, 'Two lowest divisors at the first width', 20, MUTED)
    fig.label(640, 330, 'Before', 20, MUTED, 'middle')
    fig.label(866, 330, 'After adding U / 11', 20, MUTED, 'middle')
    for row, f in enumerate((target, other)):
        y = 370+57*row
        fig.label(37, y+10, ' + '.join(map(str, f.parts)), 24, BLUE if not row else GOLD, bold=True)
        for col, (x, n) in enumerate(((640, left), (866, right))):
            win = col == row
            if win:
                fig.add('rect', x=x-84, y=y-23, rx=6, width=168, height=48, fill=BLUE if not row else GOLD)
            fig.label(x, y+10, f'{f.divisor(n):,}', 26, PAPER if win else INK, 'middle', win, True)
    fig.line(37, 474, 963, 474)
    fig.label(37, 518, 'The smaller divisor wins. Dropping one factor of 11 from the period changes the winner.', 21)
    fig.save('displaced-19.svg')


if __name__ == '__main__':
    draw()
    nineteen()
