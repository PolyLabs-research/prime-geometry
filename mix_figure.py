"""Draw the first four values and both full traces of the translated sum."""

from pathlib import Path

from figures import BLUE, GOLD, INK, MUTED, PAPER, Figure
from mix_checks import UNIT, load


def draw():
    trace = load(Path(__file__).with_name('mix-trace.csv'))
    assert len(trace) == 2*4097
    scans = [trace[:4097], trace[4097:]]
    values = [[(v['lo']+v['hi'])/(2*UNIT*10**6) for v in scan] for scan in scans]
    short_max = max(abs(x) for series in values for x in series[:4])
    long_max = 7000
    assert max(abs(x) for series in values for x in series) < long_max
    title = 'How soon does the sum change sign?'
    desc = ('Shifting the weights while keeping the same prime rows reverses the sum at '
            'shift 3 for m = 69,694,507 and at shift 1 for m = 87,931,248. '
            'The lower charts show every integer shift through 4,096.')
    fig = Figure(678, title, desc)
    fig.label(36, 53, title, 36, bold=True)
    fig.label(36, 91, 'Hold the prime rows fixed. Move the weights one quotient position at a time.', 22, MUTED)
    fig.line(36, 117, 964, 117)
    fig.line(500, 139, 500, 592)
    for i, (scan, data) in enumerate(zip(scans, values)):
        left = 38+484*i
        first = next(x for x in range(1, len(data)) if data[x]*data[0] < 0)
        assert first == [3, 1][i]
        fig.label(left, 160, f'm = {scan[0]["m"]:,}', 23, INK, bold=True, mono=True)
        fig.label(left+440, 159, f'Flips at {first}', 22, GOLD, 'end', True)
        fig.label(left, 195, 'Signed sum in millions', 19, MUTED)
        base = 295
        fig.line(left, base, left+440, base, MUTED, 1.5)
        for x, v in enumerate(data[:4]):
            xp = left+55+110*x
            yp = base-67*v/short_max
            colour = GOLD if x == first else BLUE
            fig.line(xp, base, xp, yp, colour, 38)
            fig.label(xp, yp+(-9 if v > 0 else 24), f'{v:+.1f}'.replace('-', '−'),
                      20, colour, 'middle', True, True)
            fig.label(xp, 417, f'x = {x}', 18, INK, 'middle', mono=True)
        fig.line(left, 438, left+440, 438)
        flips = sum(a*b < 0 for a, b in zip(data, data[1:]))
        fig.label(left, 472, f'{flips} sign changes in 4,096 shifts', 21, INK, bold=True)
        fig.line(left, 533, left+440, 533, MUTED, 1)
        points = ' '.join(f'{left+440*x/4096:.1f},{533-46*v/long_max:.1f}'
                          for x, v in enumerate(data))
        fig.add('polyline', points=points, stroke=BLUE, fill='none',
                stroke_width=1.6, stroke_linejoin='round')
        for x in (0, 2048, 4096):
            fig.label(left+440*x/4096, 608, f'{x:,}', 18, MUTED,
                      'start' if x == 0 else 'end' if x == 4096 else 'middle', mono=True)
    fig.label(500, 652, 'The lower charts span −7 to +7 billion. Each centre line marks zero.',
              19, MUTED, 'middle')
    fig.save('mix-reversals.svg')


if __name__ == '__main__':
    draw()
