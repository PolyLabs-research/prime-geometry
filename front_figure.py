"""Draw the first interval before another copy enters, using the checked CSV."""

import csv
from pathlib import Path

from figures import BLUE, GOLD, INK, MUTED, PAPER, Figure


def draw():
    with Path(__file__).with_name('front-examples.csv').open() as f:
        rows = [{k: int(v) for k, v in row.items()} for row in csv.DictReader(f)]
    assert len(rows) == 2
    a = rows[0]['a']
    assert a == 285 and all(row['a'] == a and row['e'] == row['d'] + 1 for row in rows)
    title = 'When does the second copy enter?'
    desc = ('Each line starts at the first surviving quotient. The next copy enters after 285 '
            'quotients. In the first example its arrival coincides with the band boundary. '
            'In the second it arrives 35 quotients before the boundary.')
    fig = Figure(521, title, desc)
    fig.label(36, 52, title, 35, bold=True)
    fig.label(36, 90, 'Start at the first surviving quotient and count to the right. Each bar spans one band.', 21, MUTED)
    left = 297
    scale = 2
    cut = left + scale*a
    fig.label(36, 143, 'Square root m', 19, MUTED)
    fig.label(left, 143, 'First copy starts', 19, BLUE)
    fig.label(cut, 143, 'Second copy enters', 19, GOLD, 'middle')
    fig.line(36, 159, 964, 159)
    for i, row in enumerate(rows):
        m, d, e, w = (row[key] for key in ('m', 'd', 'e', 'weight'))
        assert a*(e-d) <= d and row['rows'] == m*m//(a*d) - m*m//(a*e)
        y = 211+121*i
        fig.label(36, y+6, f'{m:,}', 25, INK, bold=True, mono=True)
        fig.label(36, y+45, f'd = {d}   e = {e}', 19, MUTED, mono=True)
        end = left+scale*d
        fig.line(left, y, cut, y, BLUE, 42)
        if end > cut:
            fig.line(cut, y, end, y, GOLD, 42)
            fig.label((end+cut)/2, y+7, d-a, 21, PAPER, 'middle', True, True)
        fig.label((left+cut)/2, y+7, f'{a} quotients at weight −{abs(w)}', 22, PAPER, 'middle', True)
        fig.line(end, y-27, end, y+27, INK, 2)
        fig.label(left, y+53, f'{row["rows"]:,} rows', 21, INK, mono=True)
        fig.label(end, y+53, f'Band ends at +{d}', 19, MUTED, 'end')
    fig.line(cut, 162, cut, 187, GOLD, 2, stroke_dasharray='5 5')
    fig.line(cut, 276, cut, 366, GOLD, 2, stroke_dasharray='5 5')
    fig.line(36, 415, 964, 415)
    fig.label(36, 456, 'The blue interval has one weight throughout.', 24, BLUE, bold=True)
    fig.label(36, 491, 'Its signed total needs just two values of the prime error, one at each endpoint.', 21)
    fig.save('front-interval.svg')


if __name__ == '__main__':
    draw()
