"""Plot common shifts and the direct test at shift zero, from the saved scans."""

from math import log
from figures import BLUE, GOLD, CORAL, INK, MUTED, PAPER, Figure
from common_checks import HALF, TRACE, UNIT, load


def mid(row, key):
    return (row[key+'_lo']+row[key+'_hi'])/(2*UNIT)


def draw():
    traces, halves = load(TRACE), load(HALF)
    title = 'How much cancels between widths?'
    desc = ('Across 4,096 common shifts the cost by width exceeds the target in both scans. '
            'Adding signed pairs by the power of two dividing each width stays below it. '
            'At the starting point the 18 class contributions have both signs.')
    fig = Figure(815, title, desc)
    fig.label(36, 51, title, 36, bold=True)
    fig.label(36, 91, 'Complete pairs on the larger rows. Take one absolute value per width or per class.', 21, MUTED)
    for x, label, colour in [(37, 'Per width', GOLD), (251, 'Per class', BLUE), (464, 'Target S = m log² m', INK)]:
        fig.line(x, 129, x+41, 129, colour, 4, stroke_dasharray='7 5' if colour==INK else 'none')
        fig.label(x+52, 136, label, 20, colour, bold=True)
    fig.line(500, 170, 500, 457)
    fig.line(37, 474, 963, 474)
    fig.label(36, 516, 'At shift zero we can use one half-period per width', 26, bold=True)
    fig.label(36, 550, 'Signed contributions from all rows, as a percentage of S. Each bar combines one class.', 20, MUTED)
    fig.line(500, 577, 500, 750)
    for i, m in enumerate(sorted({r['m'] for r in traces})):
        scan = [r for r in traces if r['m'] == m]
        half = [r for r in halves if r['m'] == m]
        s = m*log(m)**2
        left = 87 + 483*i
        right = left+392
        fig.label(left, 185, f'm = {m:,}', 21, INK, bold=True, mono=True)
        for y in (0, 1, 2):
            h = 407-79*y
            fig.line(left, h, right, h, INK if y==1 else '#314651', 1.5, stroke_dasharray='6 5' if y==1 else 'none')
            fig.label(left-12, h+6, ['0','S','2S'][y], 17, MUTED, 'end')
        for key, colour in [('width_abs',GOLD),('v2_abs',BLUE)]:
            pts = [(0,0)]+[(r['x'],mid(r,key)/s) for r in scan]
            # Retain each 8-offset bucket's extrema in their original order.
            shown = [(0,0)]
            for j in range(1,len(pts),8):
                bucket = pts[j:j+8]
                shown.extend(sorted({min(bucket,key=lambda p:p[1]),max(bucket,key=lambda p:p[1])}))
            coords = ' '.join(f'{left+392*x/4096:.2f},{407-79*y:.2f}' for x,y in shown)
            fig.add('polyline', points=coords, stroke=colour, stroke_width=1.9,
                    fill='none', stroke_linejoin='round')
            if key == 'width_abs':
                first = next(x for x,y in pts if y > 1)
                x0 = left+392*first/4096
                fig.dot(x0, 328, 5, PAPER, stroke=GOLD, stroke_width=2)
                fig.line(x0, 320, x0, 230, MUTED, 1.2, stroke_dasharray='3 4')
                fig.label(x0, 218, f'{first}', 18, GOLD, 'middle', True, True)
        for a, label, align in [(left,'0','start'), ((left+right)/2,'Common shift','middle'), (right,'4,096','end')]:
            fig.label(a, 438, label, 18, MUTED, align)
        fig.label(left, 590, f'm = {m:,}', 19, INK, bold=True, mono=True)
        values = [-(mid(r,'small')+mid(r,'large'))/(2*s) for r in half]
        fig.label(right, 590, f'Cost {sum(map(abs,values)):.2%}', 18, INK, 'end')
        for y in (-5,0,5):
            h = 669-10*y
            fig.line(left, h, right, h, MUTED if not y else '#314651', 1.4)
            fig.label(left-9, h+6, {-5:'−5%',0:'0',5:'+5%'}[y], 16, MUTED, 'end')
        for k,v in enumerate(values):
            xp = left+392*(k+.5)/18
            fig.line(round(xp,2), 669, round(xp,2), round(669-1000*v,2), BLUE if v>0 else CORAL, 15)
            if k in (0,4,8,12,17):
                fig.label(round(xp,2), 754, k, 16, MUTED, 'middle', mono=True)
    fig.label(500, 794, 'Class k contains widths equal to 2ᵏ times an odd number.', 20, MUTED, 'middle')
    fig.save('common-shifts.svg')


if __name__ == '__main__':
    draw()
