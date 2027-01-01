"""Compare two targets sharing all totals. Rebuild the numbers from offsets."""

from figures import Figure, BLUE, GRID, GOLD, INK, MUTED
from reading_checks import example


def draw():
    rows = example()
    fig = Figure(622, 'The same six operations can need seven readings or four',
                 'At 324 twos, spend 12 on raises and 12 on repeats. Sizes 2, 4 and 6 on '
                 'both sides require seven readings. Using size 4 throughout requires four. '
                 'The counts after each reading are computed among 94,234 rivals.')
    fig.label(36, 52, 'Same budget, different minimum', 36, INK, bold=True)
    fig.label(962, 50, '324 TWOS', 20, MUTED, 'end', True, True)
    fig.label(36, 91, 'Three raises and three repeats. Each list costs 12. Both targets start with 94,234 rivals.', 21, MUTED)
    for index, (group, samples, offsets, counts) in enumerate(rows):
        top = 117 + index*209
        colour = BLUE if index == 0 else GOLD
        fig.line(36, top, 964, top)
        label = ', '.join(map(str, group))
        fig.label(36, top+39, f'Raise {label}   ·   Repeat {label}', 25, INK, bold=True)
        fig.label(961, top+39, f'{len(samples)} readings needed', 23, colour, 'end', True)
        for j, lab in enumerate(['Position', 'Offset', 'Rivals left']):
            fig.label(36, top+86+39*j, lab, 19, MUTED)
        dx = 785 / len(samples)
        for j, (i, x, n) in enumerate(zip(samples, offsets, counts)):
            mid = round(173+(j+0.5)*dx, 1)
            fig.add('rect', x=round(mid-0.5*dx+4, 1), y=top+58,
                    width=round(dx-8, 1), height=127, rx=9,
                    fill=colour, fill_opacity=0.08 if n else 0.18)
            fig.label(mid, top+87, i, 20, colour, 'middle', True, True)
            fig.label(mid, top+125, x, 20, INK, 'middle', False, True)
            fig.line(mid-32, top+137, mid+32, top+137, GRID, 1)
            fig.label(mid, top+168, f'{n:,}', 22, INK if n else colour, 'middle', True, True)
    fig.line(36, 535, 964, 535)
    fig.label(36, 572, 'Read from left to right. Each position rules out rivals whose offset differs.', 20, INK)
    fig.label(36, 602, 'Positions start at zero. The minimum holds over all choices of positions.', 18, MUTED)
    fig.save('readings.svg')


if __name__ == '__main__':
    draw()
