"""Plot the exact longest return and its nine cubic branches for six twos."""

from math import log10

from figures import BLUE, GOLD, GRID, INK, MUTED, PAPER, Figure
from growth import six_periods

DIVISORS = (2, 4, 6, 8, 12, 18, 24, 36, 72)


def draw():
    f = Figure(640, "Six twos and the last change of winner",
               "The longest first return at each width from 10 to 150 pairs. "
               "The partition 5+1 wins at 10, 12, 16, 18, 24, 36 and 72 pairs. "
               "The partition 3+2+1 wins at all other widths shown and always wins "
               "from 73 onward. The maximum jumps from 5,321 to 84,114 turns at that step.")
    f.label(40, 52, "Six twos. How long can a return take?", 32, INK, bold=True)
    f.label(40, 88, "Each point marks the longest first return at that width.", 20, MUTED)
    f.dot(666, 81, 6, BLUE)
    f.label(682, 88, "3 + 2 + 1", 19, BLUE, bold=True)
    f.add("path", d="M853 73l8 8-8 8-8-8Z", fill=GOLD)
    f.label(871, 88, "5 + 1", 19, GOLD, bold=True)

    def x(n):
        return 128 + (n - 10) * 5.66

    def y(t):
        return round(455 - 74*(log10(t) - 2), 2)

    f.label(40, 132, "Turns", 17, MUTED, bold=True)
    for i in range(2, 7):
        h = y(10**i)
        f.label(111, h+6, f"{10**i:,}", 16, MUTED, "end", mono=True)
        f.line(128, h, 940, h, GRID, 1)
    for n in range(10, 151, 20):
        f.label(x(n), 495, n, 16, MUTED, "middle", mono=True)
    f.label(957, 495, "pairs", 16, MUTED, "middle")
    for d in DIVISORS:
        pts = " ".join(f"{x(n):.2f},{y((n*(n-1)*(n-9)+72)/d)}" for n in range(73, 151))
        f.add("polyline", points=pts, fill="none", stroke="#3b6170", stroke_width=1.3)
    for n in (72, 73):
        f.line(x(n), 150, x(n), 468, MUTED, 1.2, stroke_dasharray="3 5")
    for n in sorted(range(10, 151), key=lambda n: six_periods(n)[1] > six_periods(n)[0]):
        c, q = six_periods(n)
        cx, cy = round(x(n), 2), y(max(c, q))
        if c > q:
            f.dot(cx, cy, 4.5, BLUE, stroke=PAPER, stroke_width=1)
        else:
            f.add("path", d=f"M{cx} {cy-7}l7 7-7 7-7-7Z", fill=GOLD, stroke=PAPER, stroke_width=1)
    for n in (72, 73):
        c, q = six_periods(n)
        cx, cy = x(n), y(max(c, q))
        col = BLUE if c > q else GOLD
        f.dot(cx, cy, 11, "none", stroke=col, stroke_width=1.8)
        tx = cx-57 if n == 73 else cx+51
        ty = cy-40 if n == 73 else cy+56
        f.line(cx-9 if n == 73 else cx+9, cy-9 if n == 73 else cy+9, tx, ty, col, 1.5)
        f.label(tx-6 if n == 73 else tx+6, ty+4, f"{n} pairs", 18, col,
                "end" if n == 73 else "start", True)
    f.line(38, 517, 962, 517)
    f.label(40, 553, "72 pairs", 21, GOLD, bold=True)
    f.label(40, 599, f"{max(six_periods(72)):,} turns", 30, INK, bold=True)
    f.label(294, 553, "73 pairs", 21, BLUE, bold=True)
    f.label(294, 599, f"{max(six_periods(73)):,} turns", 30, INK, bold=True)
    f.line(550, 538, 550, 614)
    f.label(582, 553, "From 73 pairs onwards", 20, INK, bold=True)
    f.label(582, 582, "The same partition always wins.", 19, MUTED)
    f.label(582, 609, "The divisor repeats every 72 pairs.", 18, MUTED)
    f.save("growth.svg")


if __name__ == "__main__":
    draw()
