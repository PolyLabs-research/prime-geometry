"""Draw the two starts with the same partition and different spacing periods."""

from math import cos, pi, sin

from check import turn
from elimination import layers, period
from figures import BLUE, GOLD, GRID, INK, MUTED, PAPER, Figure


def draw():
    f = Figure(552, "Moving one high choice halves the first return",
               "Thirteen pairs, six twos. The same partition 2+2+1+1 gives two different "
               "periods. Extra marks in gaps 1 and 5 repeat every six places. Moving the "
               "first mark to gap 2 makes them opposite and halves 94 turns to 47.")
    f.label(500, 46, "Move one high choice. Halve the wait.", 32, INK, "middle", True)
    f.label(500, 84, "Thirteen pairs   ·   Six twos   ·   The same partition 2 + 2 + 1 + 1", 21, MUTED, "middle")
    f.line(500, 117, 500, 508)
    for cx, colour, pos in [(250, BLUE, 2), (750, GOLD, 3)]:
        x = sum(1 << (i - 1) for i in [pos, 5, 6, 9, 10, 12])
        row = layers(x, 13, 6)[0]
        f.label(cx, 138, f"Pair {pos} high", 23, INK, "middle", True)
        for j in range(13):
            bit = (x >> j) & 1
            px = cx + (j - 6) * 32
            moved = j + 1 == pos
            fill = colour if moved else GRID if bit else PAPER
            f.add("rect", x=px-13.5, y=158, width=27, height=35, rx=5, fill=fill,
                  stroke=colour if moved else GRID, stroke_width=1.5)
            f.label(px, 183, bit, 20, PAPER if moved else INK if bit else MUTED,
                    "middle", True, mono=True)

        f.label(cx, 231, "Extra pairs in six gaps", 19, MUTED, "middle")
        r, cy = 75, 340
        f.dot(cx, cy, r, "none", stroke=GRID, stroke_width=2)
        for j, count in enumerate(row.gaps):
            a = j * 2*pi / row.width
            px, py = cx + r*sin(a), cy - r*cos(a)
            f.dot(px, py, 15, colour if count else PAPER, stroke=colour if count else GRID,
                  stroke_width=2)
            f.label(px, py + 6, j + 1, 17, PAPER if count else MUTED, "middle", True)
        f.label(cx, cy - 5, row.spacing, 30, colour, "middle", True)
        f.label(cx, cy + 17, "steps", 16, MUTED, "middle")
        f.label(cx, 469, f"Pattern repeats after {row.spacing} steps", 20, INK, "middle")
        turns = period(x, 13, 6)
        y = x
        for k in range(1, turns + 1):
            y = turn(y, 13, 6)
            assert (y == x) == (k == turns)
        f.label(cx, 518, f"{turns} turns", 37, colour, "middle", True)
    f.save("spacing.svg")


if __name__ == "__main__":
    draw()
