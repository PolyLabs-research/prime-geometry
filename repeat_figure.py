"""Draw two endpoint examples and the normalized costs from repeat_checks.py."""

import csv

from figures import BLUE, CORAL, GOLD, GRID, INK, MUTED, PAPER, Figure
from repeat_checks import DATA, ROOT, expand, load, order, widths


def draw():
    title = 'What cancels at a repeated endpoint?'
    desc = ('At denominator 2,560 two opposite terms in class 9 cancel exactly. '
            'At 4,096 four classes keep separate coefficients. The cost of bounding '
            'the samples separately drops about 80 percent after merging.')
    f = Figure(718, title, desc)
    f.label(36, 52, title, 36, bold=True)
    f.label(37, 94, 'Both scans have the same coefficients here. Only terms in the same class can cancel.', 21, MUTED)
    examples = load(ROOT/'mix-examples.csv')
    for sample in examples:
        w = widths(sample)
        _, _, merged = expand(sample)
        terms = sorted((u, 2*c) for u, c in w.items() if 2560 % u == 0 and order(u) == 9)
        assert terms == [(512, 384), (2560, -384)]
        assert all(b != 2560 for _, b in merged)
        cols = sorted((k, v) for (k, b), v in merged.items() if b == 4096)
        assert cols == [(9, -384), (10, -384), (11, -768), (12, 1536)]
    f.line(500, 128, 500, 359)
    for x, label in [(37, 'Denominator 2,560'), (540, 'Denominator 4,096')]:
        f.label(x, 151, label, 24, bold=True)
    for i, (u, c) in enumerate(terms):
        x = 128+211*i
        f.label(x, 199, f'Width {u:,}', 20, MUTED, 'middle')
        f.add('rect', x=x-83, y=218, width=166, height=55, rx=7, fill=BLUE if c>0 else CORAL)
        f.label(x, 255, f'{c:+,}'.replace('-', '−'), 28, PAPER, 'middle', bold=True, mono=True)
        f.line(x, 273, x, 291)
        f.line(x, 291, 234, 291)
    f.line(234, 291, 234, 311)
    f.label(234, 342, 'Class 9 adds to zero', 22, INK, 'middle', bold=True)
    for i, (k, c) in enumerate(cols):
        y = 189+i*33
        f.label(540, y+6, f'Class {k}', 19, MUTED)
        x = 761+0.073*c
        col = BLUE if c > 0 else CORAL
        f.line(761, y, x, y, col, 15)
        f.label(x+(9 if c>0 else -9), y+6, f'{c:+,}'.replace('-', '−'), 18, col,
                'start' if c > 0 else 'end', mono=True, bold=True)
    f.line(761, 174, 761, 303, MUTED, 1)
    f.label(750, 342, 'Four separate coefficients survive', 21, INK, 'middle', bold=True)
    f.line(37, 383, 963, 383)
    f.label(37, 430, 'How much does merging save?', 27, bold=True)
    f.label(37, 467, 'Cost for errors bounded by 1/√b, divided by √A. Smaller values give tighter bounds.', 21, MUTED)
    with DATA.open() as stream:
        records = [row for row in csv.DictReader(stream) if row['k'] == '-1']
    assert len(records) == 2
    for i, row in enumerate(records):
        x = 297+360*i
        f.label(x, 520, f"m = {int(row['m']):,}", 21, INK, mono=True, bold=True)
        for j, (name, key, col) in enumerate([('Before merging', 'before', GOLD),
                                              ('After merging', 'after', BLUE),
                                              ('Exact worst case', 'max_cost', CORAL)]):
            val = float(row[key])
            y = 566+j*52
            if i == 0:
                f.label(37, y+7, name, 21, INK)
            f.line(x, y, x+4*val, y, col, 17)
            f.label(x+4*val+10, y+7, f'{val:.2f}', 20, col, mono=True, bold=True)
    f.save('repeat-endpoints.svg')


if __name__ == '__main__':
    draw()
