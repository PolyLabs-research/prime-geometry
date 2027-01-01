"""Draw the five disjoint ways to change a paired partition at 230 twos."""

from figures import BLUE, CORAL, GOLD, GRID, INK, MUTED, PAPER, Figure
from periods import contenders
from square_core import build


def draw():
    k = 20
    target = build(k, [4, 6], [6, 4])
    probes = (3, 4, 6, 15, 19)
    readings = tuple(target.offsets[i] for i in probes)
    assert readings == (429, 415, 384, 193, 43)
    fs = contenders(230)
    assert len(fs) == 24842
    assert [f for f in fs if tuple(f.offsets[i] for i in probes) == readings] == [target]
    rows = [([1, 3, 6], [6, 4]), ([5, 5], [6, 4]), ([4, 7], [5, 4]),
            ([4, 6], [5, 5]), ([4, 6], [6, 3, 1])]
    fig = Figure(564, 'Five readings identify two raises and two repeats',
                 'At 230 twos compare raises 4 and 6 and repeats 6 and 4 to five rivals. '
                 'They change disjoint groups of offsets. Reading positions 3, 4, 6, 15 '
                 'and 19 rules them all out and also rules out every other leading rival.')
    fig.label(36, 51, 'Why four readings can never be enough here', 33, INK, bold=True)
    fig.label(36, 89, 'Start with raises 4 and 6 and repeats 6 and 4. Each rival changes a different set of positions.', 20, MUTED)
    fig.line(36, 116, 964, 116)
    fig.label(36, 153, 'Rival raises', 18, BLUE, bold=True)
    fig.label(172, 153, 'Repeats', 18, CORAL, bold=True)
    fig.label(299, 153, 'Position in the list of offsets', 18, INK, bold=True)
    fig.label(958, 153, '230 twos', 18, MUTED, 'end')

    def xpos(i):
        return round(312+33.3*i, 1)

    for i in range(k):
        fig.label(xpos(i), 189, i, 16, GOLD if i in probes else MUTED, 'middle', i in probes, True)
    seen = set()
    for j, (h, v) in enumerate(rows):
        f = build(k, h, v)
        y = 223 + 44*j
        diff = {i for i in range(k+1) if f.offsets[i] != target.offsets[i]}
        assert not diff & seen and diff.intersection(probes) == {probes[j]}
        seen.update(diff)
        fig.label(36, y+7, ' '.join(map(str, h)), 21, BLUE, mono=True)
        fig.label(172, y+7, ' '.join(map(str, v)), 21, CORAL, mono=True)
        for i in range(k):
            x = xpos(i)
            if i in diff:
                fig.add('rect', x=round(x-14, 1), y=y-14, width=28, height=28,
                        rx=5, fill=GOLD if i == probes[j] else '#50879b')
                if i == probes[j]:
                    fig.dot(x, y, 6, PAPER)
            else:
                fig.dot(x, y, 3.5, '#455d69')
    fig.line(36, 437, 964, 437)
    fig.dot(46, 469, 4, '#668597')
    fig.label(63, 476, 'Same offset', 19, MUTED)
    fig.add('rect', x=221, y=459, width=20, height=20, rx=4, fill='#50879b')
    fig.label(251, 476, 'Changed offset', 19, MUTED)
    fig.add('rect', x=447, y=459, width=20, height=20, rx=4, fill=GOLD)
    fig.dot(457, 469, 4.5, PAPER)
    fig.label(478, 476, 'One reading that detects the change', 19, GOLD)
    fig.label(36, 530, 'Read positions 3, 4, 6, 15 and 19 to rule out all 24,841 rivals.', 24, INK, bold=True)
    fig.save('paired.svg')


if __name__ == '__main__':
    draw()
