"""Draw the two comparisons at budget 26 directly from the local tables."""
from figures import Figure, BLUE, GOLD, GRID, MUTED, PAPER
from growth import candidates
from periods import components, contenders, joint_period


def comparisons():
    fs = contenders(26)
    assert len(fs) == 36
    target = 19
    assert fs[target].parts == (8, 5, 4, 3, 2, 1, 1, 1, 1)
    waits = sorted((turns, parts) for parts, turns in candidates(405, 26))
    assert waits[-1] == (62_947_539_624_988, fs[target].parts)
    assert waits[-2][0] == 27_979_984_832_858
    threes = dict(components(26, fs))[3]
    assert max(threes) == 243 and [i for i, x in enumerate(threes) if x == 243] == [target]
    step = joint_period(26, fs)//3
    for n, expected in [(405, [(48, 112)]*3), (1259, [(8748, 4), (2916, 4), (2916, 4)])]:
        pairs = []
        for j in range(3):
            ds = [f.divisor(n+j*step) for f in fs]
            value = ds.pop(target)
            pairs.append((value, min(ds)))
        assert pairs == expected
        yield n, pairs


def draw():
    fig = Figure(618, 'A winner can hide its own period',
                 'At 26 twos the only partition needing a factor of 243 wins at 405. '
                 'Its divisor stays at 48 after steps of one third of the combined period. '
                 'Starting at 1,259 its divisor changes from 8,748 to 2,916. '
                 'A rival already has divisor 4 at all three widths.')
    fig.label(40, 60, 'A winner can hide its own period', 39, bold=True)
    fig.label(41, 103, '26 twos    /    36 candidates    /    Each column moves one third of the full period.', 21, MUTED)
    fig.line(40, 130, 960, 130)
    fig.label(40, 175, 'Width', 20, MUTED)
    for j, title in enumerate(('Start', 'One step', 'Two steps')):
        fig.label(444+203*j, 175, title, 21, MUTED, 'middle', True)
    for i, (n, pairs) in enumerate(comparisons()):
        y = 219+181*i
        fig.label(40, y, f'Start at {n:,} pairs', 23, bold=True)
        for line, label in enumerate(('Divisor of 8 + 5 + 4 + 3 + 2 + 1×4', 'Best of the other 35')):
            cy = y + 43+50*line
            fig.label(41, cy+7, label, 19, GOLD if not line else BLUE)
            for j, ds in enumerate(pairs):
                cx = 444+203*j
                colour = GOLD if not line else BLUE
                win = ds[line] == min(ds)
                fig.add('rect', x=cx-85, y=cy-20, width=170, height=40, rx=6,
                        fill=colour if win else '#192e39')
                fig.label(cx, cy+8, f'{ds[line]:,}', 23, PAPER if win else colour, 'middle', True, True)
                if j < 2:
                    fig.label(cx+101, cy+7, '→', 20, MUTED, 'middle')
        fig.line(40, y+138, 960, y+138, GRID)
    fig.label(500, 583, 'The smaller divisor wins. The change from 8,748 to 2,916 never reaches the minimum.',
              20, anchor='middle', bold=True)
    fig.save('winning.svg')


if __name__ == '__main__':
    draw()
