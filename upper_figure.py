"""Pair five hits, then compare the cost of grouping the large-row data."""

from math import log
from pathlib import Path

from figures import BLUE, GOLD, CORAL, GRID, INK, MUTED, PAPER, Figure
from mix_checks import UNIT, load


def draw():
    data = load(Path(__file__).with_name('upper-examples.csv'))
    last = {row['m']: row for row in data}
    assert len(last) == 2
    title = 'Where do the larger rows cancel?'
    desc = ('At width three, five hits give two opposite pairs and one leftover. '
            'In two scans the cost per pair is about 75% of the target. '
            'Taking magnitudes only after summing at each width costs less than 8%.')
    fig = Figure(728, title, desc)
    fig.label(36, 53, title, 36, bold=True)
    fig.label(36, 94, 'A small example', 23, bold=True)
    fig.label(250, 94, 'Add 2 to each quotient. Mark multiples of 3 with alternating signs.', 21, MUTED)

    def at(t):
        return 65 + (t-12)*66

    hits = [t for t in range(12, 26) if (t+2) % 3 == 0]
    assert hits == [13, 16, 19, 22, 25]
    fig.line(at(12), 173, at(25), 173, GRID, 3)
    for t in range(12, 26):
        x = at(t)
        fig.label(x, 135, t, 20, INK if t in hits else MUTED, 'middle', mono=True)
        if t not in hits:
            fig.dot(x, 173, 4, MUTED)
            continue
        colour = CORAL if t == hits[-1] else BLUE
        fig.dot(x, 173, 20, colour)
        sign = '+' if (t+2)//3 % 2 else '−'
        fig.label(x, 182, sign, 28, PAPER, 'middle', True)
    for a, b in (hits[:2], hits[2:4]):
        for t in [a, b]:
            fig.line(at(t), 199, at(t), 210, BLUE, 2)
        fig.line(at(a), 210, at(b), 210, BLUE, 2)
        fig.label((at(a)+at(b))/2, 243, f'Band {a} − band {b}', 21, BLUE, 'middle', True)
    fig.line(at(25), 199, at(25), 210, CORAL, 2)
    fig.label(962, 243, 'One hit left', 21, CORAL, 'end', True)
    fig.label(36, 284, 'Pairing from the left puts any leftover at the narrow end, nearest the cutoff m.', 21, MUTED)
    fig.line(36, 311, 964, 311)
    fig.label(36, 356, 'When do we take absolute values?', 27, bold=True)
    fig.label(36, 392, 'Final step on rows above m, as a percentage of m log² m. Lower means more cancellation.', 20, MUTED)
    keys = [('pair_abs', 'After each pair'), ('dyadic_abs', 'Per width and range'),
            ('width_abs', 'Per width, all ranges')]
    for i, (m, row) in enumerate(last.items()):
        colour = BLUE if i == 0 else GOLD
        x = 300 + 350*i
        fig.line(x, 435, x+26, 435, colour, 12)
        fig.label(x+40, 442, f'm = {m:,}', 21, colour, mono=True)
        for k, (key, label) in enumerate(keys):
            y = 490 + 73*k
            if i == 0:
                fig.label(36, y+18, label, 21, bold=True)
            scale = UNIT*m*log(m)**2
            value = row[key+'_hi']/scale
            assert f'{value:.2%}' == f'{row[key+"_lo"]/scale:.2%}'
            dy = y+29*i
            fig.line(300, dy, 300+round(value*700, 2), dy, colour, 20)
            fig.label(313+round(value*700, 2), dy+7, f'{value:.2%}', 19, colour, mono=True)
    fig.label(36, 707, 'Group pairs by their first quotient in doubling ranges. Unmatched hits are excluded.', 19, MUTED)
    fig.save('upper-pairs.svg')


if __name__ == '__main__':
    draw()
