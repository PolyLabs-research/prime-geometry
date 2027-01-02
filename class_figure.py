"""Show the isolated class and its signed components on the two scanned heights."""

from math import log

from class_checks import DATA, ROOT
from figures import BLUE, CORAL, GOLD, GRID, INK, MUTED, Figure
from mix_checks import UNIT, load


def signed(x):
    return f'{x:+.3f}%'.replace('-', '−')


def draw():
    samples = load(ROOT/'mix-examples.csv')
    u = 2**17
    rows = {r['m']: r for r in load(DATA) if r['u'] == u}
    title = 'When one width fills a whole class'
    description = ('In both scans the only width divisible by exactly seventeen factors of two '
                   'is 131,072. Its two terms contribute about 12% and −12% of the target. '
                   'The remaining contribution is less than half a percent in magnitude.')
    f = Figure(686, title, description)
    f.label(36, 51, title, 36, bold=True)
    f.label(37, 91, 'Class 17 contains odd multiples of 131,072. The next one, 393,216, lies past both limits.', 21, MUTED)
    f.label(37, 147, 'Widths from the endpoint A to the limit U', 24, bold=True)
    x = lambda v: 262 + (v-76000)*0.0057
    f.line(x(u), 187, x(u), 270, BLUE, 2, stroke_dasharray='4 4')
    f.label(x(u), 180, f'{u:,}', 19, BLUE, 'middle', bold=True, mono=True)
    f.line(37, 301, 963, 301)
    f.label(37, 345, 'What survives at the starting point?', 26, bold=True)
    f.label(37, 379, 'Signed contributions of class 17 as a percentage of the target S = m log² m', 21, MUTED)
    for i, (text, colour) in enumerate([('Endpoint', GOLD), ('Alternating sum', CORAL), ('Combined', BLUE)]):
        xx = [45, 257, 549][i]
        f.dot(xx, 415, 6, colour)
        f.label(xx+15, 422, text, 20, colour, bold=True)
    origin = 590
    f.line(origin, 445, origin, 655, MUTED, 1.4)
    f.line(37, 550, 963, 550, GRID)
    for i, sample in enumerate(samples):
        m, a, r, e = (sample[k] for k in ('m', 'a', 'r', 'e'))
        A, U = a*e, 2*a*r
        assert A <= u <= U < 2*u
        y = 209 + 53*i
        f.label(37, y+6, f'm = {m:,}', 18, INK, mono=True)
        f.line(x(A), y, x(U), y, GRID, 10)
        f.dot(x(u), y, 8, BLUE)
        for b, side in [(A,-1), (U,1)]:
            f.line(x(b), y-10, x(b), y+10, MUTED, 2)
            f.label(x(b)+side*10, y+6, f'{b:,}', 18, MUTED, 'end' if side < 0 else 'start', mono=True)
        row = rows[m]
        c = row['coeff']
        midpoint = lambda key: (row[key+'_lo']+row[key+'_hi'])/(2*UNIT)
        terms = [-c*midpoint('theta')/2, c*midpoint('alt'), -midpoint('half')/2]
        cy = 496 + 108*i
        f.label(37, cy+6, f'm = {m:,}', 18, INK, mono=True)
        for j, (v, colour) in enumerate(zip(terms, (GOLD, CORAL, BLUE))):
            h = cy + 29*(j-1)
            pct = 100*v/(m*log(m)**2)
            side = 1 if pct > 0 else -1
            end = origin + 20*pct
            f.line(origin, h, end, h, colour, 13)
            f.label(end+side*10, h+6, signed(pct), 18, colour,
                    'start' if side > 0 else 'end', bold=True, mono=True)
    f.save('class-endpoint.svg')


if __name__ == '__main__':
    draw()
