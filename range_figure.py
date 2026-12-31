"""Align triangular rows by the overlap at the end, excluding single-centre cases."""

from csv import DictReader
from pathlib import Path

from figures import BLUE, GOLD, GRID, INK, MUTED, PAPER, Figure
from growth import exponent
from periods import triangular


def draw():
    data = {}
    for name in ("losses.csv", "losses-extension.csv", "losses-range.csv"):
        with Path(__file__).with_name(name).open(newline="") as stream:
            for row in DictReader(stream):
                b = int(row["budget"])
                assert b not in data
                data[b] = int(row["removed"])
    assert sorted(data) == list(range(1, 191))
    fig = Figure(887, "Where do shorter periods occur?",
                 "Of 171 nontriangular budgets through 190, 136 have at least two "
                 "positions shared by neighbouring centres. All 136 keep the full period. "
                 "Nine and 27 have zero overlap. Twenty-six has one.")
    fig.label(38, 53, "Do two shared positions protect the period?", 34, bold=True)
    fig.label(39, 92, "Each box is a budget. Read each row backwards, starting at the last budget before a new staircase.", 19, MUTED)
    fig.line(38, 118, 960, 118)
    fig.label(40, 158, "Positions shared by neighbouring centres", 21, INK, bold=True)
    for j in range(18):
        fig.label(63+j*51, 193, j, 18, BLUE if j == 2 else MUTED, "middle", j == 2, True)

    protected = []
    for b, factor in data.items():
        k = exponent(b)
        r = b-triangular(k)
        if not r:
            continue
        j = k-r
        if j >= 2:
            protected.append(b)
        x, y = 63+51*j, 222+(k-1)*34
        bg = BLUE if j == 2 else ("#18404c" if j > 2 else GRID)
        if factor > 1:
            bg = GOLD
        fig.add("rect", x=x-23, y=y-15, width=46, height=30, fill=bg, rx=5)
        fig.label(x, y+6, b, 17, PAPER if bg in (BLUE, GOLD) else INK,
                  "middle", bg in (GOLD, BLUE), True)
    assert len(protected) == 136 and all(data[b] == 1 for b in protected)
    assert [b for b, f in data.items() if f > 1] == [9, 26, 27]

    fig.label(449, 266, "136 of 136", 40, BLUE, bold=True)
    fig.label(450, 304, "Every tested budget with at least two shared", 21, INK)
    fig.label(450, 333, "positions keeps the full formula period.", 21, INK)
    fig.label(450, 378, "The bright column marks exactly two.", 19, BLUE)
    fig.line(450, 405, 945, 405)
    fig.label(491, 452, "Three shorter periods", 25, GOLD, bold=True)
    fig.label(538, 491, "9 and 27 have no overlap.", 20, INK)
    fig.label(580, 522, "26 has a single shared position.", 20, INK)
    fig.line(39, 836, 960, 836)
    fig.label(40, 868, "Budgets 1 to 190. The 19 triangular budgets each have only one centre and are omitted.", 18, MUTED)
    fig.save("range.svg")


if __name__ == "__main__":
    draw()
