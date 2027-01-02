"""Plot the shell coefficients and the last three measured depths at cut 6."""

from figures import BLUE, CORAL, GOLD, GRID, INK, MUTED, Figure
from nest_checks import COSTS, interval, load, percent, target


def draw():
    rows = {(r['m'], r['powers']): r for r in load(COSTS) if r['cut'] == 6}
    heights = sorted({m for m, powers in rows})
    assert len(rows) == 4 and len(heights) == 2
    title = 'What cancels along a chain?'
    desc = ('At depth three, the shell weights across classes are −2, −1, 0 and +4. '
            'At both heights, adding signed contributions within each class lowers the '
            'cost for depths 6 to 8 plus the common term. With prime powers included, '
            'the two signed costs are about 59% and 26% of m times log squared m.')
    f = Figure(836, title, desc)
    f.label(36, 53, title, 36, bold=True)
    f.label(37, 94, 'One shell at depth 3 contributes to four nested samples. Add down each column.', 21, MUTED)
    xs = [225+94*i for i in range(4)]
    for x, label in zip(xs, ('h', 'h + 1', 'h + 2', 'h + 3')):
        f.label(x, 143, label, 19, MUTED, 'middle', mono=True)
    f.label(38, 143, 'Denominator', 19, MUTED)

    def number(x, y, v, size):
        s = f'{v:+}'.replace('-', '−') if v else '0'
        f.label(x, y, s, size, BLUE if v > 0 else CORAL if v < 0 else GOLD,
                'middle', bold=True, mono=True)

    weights = [0]*4
    f.add('rect', x=xs[2]-33, y=225, width=66, height=133, rx=8, fill=GRID)
    for t, key in enumerate(('p', '2p', '4p', '8p')):
        y = 181+34*t
        f.label(40, y, key, 21, INK, mono=True)
        for i in range(t+1):
            v = (1 << max(i-1, 0)) * (1 if i == t else -1)
            weights[i] += v
            number(xs[i], y, v, 21)
    assert weights == [-2, -1, 0, 4]
    f.line(37, 304, 548, 304, MUTED, 1)
    f.label(38, 342, 'Shell weight', 21, bold=True)
    for x, w in zip(xs, weights):
        number(x, 342, w, 25)

    f.label(592, 168, 'Class h + 2 drops out', 26, GOLD, bold=True)
    f.label(592, 216, 'Its two contributions have equal', 21)
    f.label(592, 246, 'size and opposite signs.', 21)
    f.label(592, 302, 'Here h counts factors of 2 in p.', 19, MUTED)
    f.label(592, 332, 'All weights omit the common 2Jₚ.', 19, MUTED)

    f.line(37, 386, 963, 386)
    f.label(37, 435, 'The last three depths in two scans', 28, bold=True)
    f.label(37, 473, 'Cost as a percentage of m log² m, including the common term and depths 6, 7 and 8.', 21, MUTED)
    for x, label, colour in ((51, 'Signed sum within each class', BLUE), (448, 'Each shell charged separately', GOLD)):
        f.dot(x, 516, 8, colour)
        f.label(x+19, 523, label, 20, colour, bold=True)
    f.label(37, 568, 'Height m', 18, MUTED)
    x0, scale = 422, 1.63
    for pct in range(0, 301, 100):
        x = x0+scale*pct
        f.label(x, 568, f'{pct}%', 18, MUTED, 'middle', mono=True)
        f.line(x, 581, x, 773)
    for index, m in enumerate(heights):
        y0 = 607+105*index
        f.label(36, y0+29, f'{m:,}', 22, INK, bold=True, mono=True)
        for powers, label in enumerate(('Primes only', 'All prime powers')):
            row = rows[m, powers]
            y = y0 + 42*powers
            f.label(183, y+7, label, 19, MUTED)
            a, b = [percent(interval(row, k), target(m), 1) for k in ('terminal', 'separate')]
            left, right = [round(x0 + scale*float(v[:-1]), 2) for v in (a, b)]
            assert left < right
            f.line(left, y, right, y, MUTED, 3)
            f.dot(left, y, 8, BLUE)
            f.dot(right, y, 8, GOLD)
            f.label(left-16, y+7, a, 19, BLUE, 'end', mono=True, bold=True)
            f.label(right+16, y+7, b, 19, GOLD, mono=True, bold=True)
    f.label(37, 810, 'These subtotals exclude depths 0 through 5.', 20, MUTED)
    f.save('nest-shells.svg')


if __name__ == '__main__':
    draw()
