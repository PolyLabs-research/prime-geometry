"""Draw the exact cutoff for selected heights in the unpaired scan."""

import csv
from collections import Counter
from pathlib import Path

from figures import BLUE, GOLD, GRID, INK, MUTED, PAPER, Figure
from stretch_checks import starts


def draw():
    with Path(__file__).with_name('combined-scan.csv').open() as stream:
        rows = {int(r['first']): r for r in csv.DictReader(stream) if r['sample'] == 'example'}
    fig = Figure(546, 'Which groups still need a bound?',
                 'Each tile gives the first band Q of one complete group. '
                 'The tail theorem covers all three groups at 920. Two early groups remain '
                 'at 9,497. The first late group that remains starts at 2,880 at m = 103,354.')
    fig.label(36, 53, 'Which groups still need a bound?', 35, bold=True)
    fig.label(36, 92, 'Each tile shows the first band Q in one complete group at square height m².', 21, MUTED)
    for x, colour, name in [(37, BLUE, 'Early group kept'), (306, GOLD, 'Late group kept'),
                            (580, GRID, 'Covered by the tail bound')]:
        fig.add('rect', x=x, y=122, width=22, height=22, rx=4, fill=colour)
        fig.label(x+34, 140, name, 20)
    fig.label(125, 185, 'm', 19, MUTED, 'end')
    fig.label(154, 185, 'Group starts Q', 19, MUTED)
    for i, m in enumerate([920, 9497, 65536, 103353, 103354, 131072]):
        row = rows[m]
        k, w = int(row['k']), int(row['weight_cost'])
        groups = Counter()
        y = 218+i*48
        fig.label(125, y+7, f'{m:,}', 20, INK, 'end', True, True)
        for j, q in enumerate(q for q in starts(m) if 2*q <= m):
            keep = q*k*k < m*w
            late = q*q >= m*k
            groups[('core_' if keep else 'tail_')+('late' if late else 'early')] += 1
            colour = (GOLD if late else BLUE) if keep else GRID
            x = 154+90*j
            fig.add('rect', x=x, y=y-19, width=84, height=38, rx=5, fill=colour)
            fig.label(x+42, y+6, f'{q:,}', 17, PAPER if keep else INK, 'middle', keep, True)
        for name in ['core_early', 'core_late', 'tail_early', 'tail_late']:
            assert groups[name] == int(row[name])
    fig.line(36, 495, 964, 495)
    fig.label(36, 527, 'At m = 103,354 the cutoff moves past 2,880. That group now needs an estimate.', 20, MUTED)
    fig.save('combined-cut.svg')


if __name__ == '__main__':
    draw()
