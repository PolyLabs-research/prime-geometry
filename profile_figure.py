"""Draw the height profiles, checking the displayed numbers by direct minimisation."""
from figures import BLUE, CORAL, GOLD, GRID, INK, MUTED, PAPER, Figure
from reading_minimum import identifies, optimal
from square_core import build
from reading_profile import profile, stable_from


def draw():
    r = 23
    stop = stable_from(r)
    assert stop == 28
    for k in (23, 24, 25):
        probes = [0, 7, k-3, k-1]
        target = build(k, [2, 8, 8], [2, 3]).offsets
        rival = build(k, [1, 1, 1], [2, 18]).offsets
        assert all(target[i] == rival[i] for i in probes) == (k == 25)
        assert identifies(k, [2, 8, 8], [2, 3], probes) == (k < 25)
        assert identifies(k, [1, 1, 8, 8], [2, 3], probes)
    fig = Figure(625, 'One step at most',
                 'Four targets each spend 23 extra twos. Their reading minima fall at height 24, '
                 'rise at height 28, rise at height 25 or stay at four. No target changes twice.')
    fig.label(36, 53, 'One step at most', 37, INK, bold=True)
    fig.label(961, 49, '23 EXTRA TWOS', 19, MUTED, 'end', True, True)
    fig.label(36, 93, 'Keep both lists fixed and add rows. Each circle gives the fewest readings needed.', 21, MUTED)
    fig.line(36, 119, 964, 119)
    fig.label(36, 157, 'Raises', 19, MUTED, bold=True)
    fig.label(205, 157, 'Repeats', 19, MUTED, bold=True)
    fig.label(360, 157, 'Height', 18, MUTED, 'end')

    def x(k):
        return 409 + 93*(k-r)

    for k in range(r, stop+1):
        fig.label(x(k), 157, k, 21, INK, 'middle', True, True)
    fig.add('rect', x=x(stop)-37, y=171, width=74, height=314, rx=14,
            fill=INK, fill_opacity=0.06)
    for row, (h, v, colour) in enumerate([
        ([1], [22], BLUE), ([9, 9], [2, 3], GOLD),
        ([2, 8, 8], [2, 3], CORAL), ([1, 1, 8, 8], [2, 3], MUTED)
    ]):
        curve = profile(h, v)
        assert curve.surplus == r
        y = 209+79*row
        if row == 2:
            fig.line(36, y-40, 964, y-40)
        for start, group in [(36, h), (205, v)]:
            fig.label(start, y+7, ', '.join(map(str, group)), 21, INK, bold=True)
        fig.line(x(r), y, 955, y, GRID, 3)
        if curve.change:
            fig.line(x(curve.change-1)+25, y, 955, y, colour, 3)
        for delta in (-7, 7):
            fig.line(945, y+delta, 957, y, colour, 3)
        for k in range(r, stop+1):
            n = curve.minimum(k)
            assert n == len(optimal(k, h, v))
            shifted = curve.change and k >= curve.change
            fig.dot(x(k), y, 24, colour if shifted else PAPER, stroke=colour, stroke_width=2)
            fig.label(x(k), y+8, n, 23, PAPER if shifted else colour, 'middle', True, True)
    fig.line(36, 504, 964, 504)
    fig.label(36, 546, 'At height 25, the bottom two targets diverge.', 24, INK, bold=True)
    fig.label(36, 581, 'Both have two raises of 8 and repeats of 2 and 3. Only the smaller raises differ.', 20, MUTED)
    fig.label(36, 610, 'Every target at this surplus has reached its final minimum by height 28.', 19, MUTED)
    fig.save('reading-profile.svg')


if __name__ == '__main__':
    draw()
