"""Show how two signed stretch totals interact before taking absolute values."""

from math import fsum, log

from figures import BLUE, CORAL, GOLD, GRID, INK, MUTED, Figure
from divisor_periods import primes_through
from interval_overlap import row_weights
from neighbour_figure import by_sign, read


def plot():
    fig = Figure(482, 'What changes when two stretches are added first?',
                 'Three groups start at Q = 210. At m = 602 both totals are positive. '
                 'At 654 and 920 they have opposite signs. Adding first brings the '
                 'relative costs down from 1.135 to 0.011 and from 1.435 to 0.250.')
    fig.label(38, 52, 'When should we take absolute values?', 34, bold=True)
    fig.label(38, 90, 'Three groups start at Q = 210. Each has the same two stretches.', 21, MUTED)
    for x, colour, name in [(151, BLUE, 'q = 210–308'), (366, GOLD, 'q = 309–418')]:
        fig.dot(x, 133, 7, colour)
        fig.label(x+16, 140, name, 20)
    fig.label(70, 141, 'm', 21, MUTED, 'middle')
    for x, name in [(734, 'Separate'), (894, 'Paired')]:
        fig.label(x, 140, name, 21, INK, 'middle', True)
    zero = 346
    for i, m in enumerate((602, 654, 920)):
        y = 200+85*i
        _, runs = by_sign(m, 210, 34)
        assert [r[:3] for r in runs] == [(210, 308, 1), (309, 418, -1)]
        x, z = (r[-1] for r in runs)
        fig.line(38, y-43, 962, y-43, GRID, 1.2)
        fig.label(70, y+7, m, 23, INK, 'middle', True, True)
        for yy, v, colour in [(y-15, x, BLUE), (y+15, z, GOLD)]:
            end = zero+v*.041
            fig.line(zero, yy, end, yy, colour, 16)
            fig.label(end+(9 if v >= 0 else -9), yy+6, f'{v:+,.0f}'.replace('-', '−'),
                      18, colour, 'start' if v >= 0 else 'end', True, True)
        fig.line(zero, y-31, zero, y+31, MUTED, 1.5)
        for xx, cost in [(734, abs(x)+abs(z)), (894, abs(x+z))]:
            r = cost/(m*log(m))
            fig.label(xx, y+9, f'{r:.3f}', 26, CORAL if r > 1 else INK, 'middle', True, True)
    fig.line(38, 413, 962, 413)
    fig.label(38, 453, 'Bars show signed subtotals. Both columns divide the cost by m log m.', 20, MUTED)
    fig.save('stretch-pairs.svg')


def budget():
    """Reconstruct all three complete groups at the peak for the summed test."""
    peak = max((r for r in read('stretch-peaks.csv') if r['reading'] == 'total_separate'),
               key=lambda r: int(r['peak_lo']))
    m = int(peak['m'])
    assert m == 920
    n = m*m
    weights = row_weights(34, 210)
    primes = set(primes_through(n//105))
    early = abs(fsum(weights[n//j]*((log(j) if j in primes else 0)-1)
                     for j in range(n//210+1, n//105+1)))
    costs = [early]
    for a in [210, 420]:
        _, runs = by_sign(m, a, 34)
        costs.append(fsum(abs(r[-1]) for r in runs))
    total = fsum(costs)
    local, overall = m*log(m), m*log(m)**2
    assert int(peak['peak_lo']) <= total/overall*10**9 <= int(peak['peak_hi'])
    fig = Figure(470, 'One group exceeds its allowance while the total fits',
                 'At m = 920, Q = 210 reaches 143.5% of its individual allowance. '
                 'The three complete groups together use just 34.1% of the total '
                 'allowance, even when every stretch is counted separately.')
    fig.label(38, 52, 'One group exceeds its allowance. The total fits.', 32, bold=True)
    fig.label(38, 90, 'At m = 920, count every stretch separately and keep the early group intact.', 20, MUTED)
    fig.label(38, 137, 'Group', 18, MUTED)
    fig.label(181, 137, 'Share of allowance used', 18, MUTED)
    fig.label(794, 137, 'Cost', 18, MUTED, 'end')
    fig.label(958, 137, 'Allowance', 18, MUTED, 'end')
    left, unit = 181, 306
    for i, (name, val) in enumerate(zip(['Q = 105', 'Q = 210', 'Q = 420', 'All three'], costs+[total])):
        y = 181+54*i+(22 if i == 3 else 0)
        limit = local if i < 3 else overall
        ratio = val/limit
        colour = GOLD if i == 3 else CORAL if ratio > 1 else BLUE
        fig.label(38, y+7, name, 21, INK, bold=True)
        fig.line(left, y, left+unit, y, GRID, 21)
        end = left+ratio*unit
        fig.line(left, y, end, y, colour, 21)
        fig.label(end+10, y+7, f'{ratio:.1%}', 19, colour, bold=True, mono=True)
        fig.label(794, y+7, f'{val:,.0f}', 20, INK, 'end', True, True)
        fig.label(958, y+7, f'{limit:,.0f}', 20, INK, 'end', False, True)
    fig.line(left+unit, 157, left+unit, 391, INK, 1.5, stroke_dasharray='4 4')
    fig.label(left+unit, 137, '100%', 17, MUTED, 'middle')
    fig.line(38, 326, 962, 326)
    fig.line(38, 405, 962, 405)
    fig.label(38, 444, 'Each group is tested against m log m. The total is tested against m (log m)².', 20, MUTED)
    fig.save('stretch-total.svg')


if __name__ == '__main__':
    plot()
    budget()
