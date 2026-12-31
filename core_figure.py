"""Draw the intersection of the aligned intervals at height fourteen."""

from figures import BLUE, GOLD, GRID, INK, MUTED, PAPER, Figure
from periods import triangular
from square_core import shared, by_centre


def draw():
    k = 14
    fig = Figure(805, "Where does the shared square pattern end?",
                 "At height 14 the common positions shrink from 6, 7 and 8 at budget 111 "
                 "to just 7 at 112 and none at 113. Grouping the candidates by centre "
                 "at 113 reveals nine overlapping stretches of seven positions each.")
    fig.label(37, 53, "Where does the shared square pattern end?", 34, bold=True)
    fig.label(38, 92, "A staircase of height 14 costs 105 twos. Each box represents one offset position.", 21, MUTED)
    fig.line(38, 117, 960, 117)
    fig.label(40, 158, "All candidates", 23, BLUE, bold=True)
    fig.label(955, 158, "Shared", 17, MUTED, "end", True)

    def row(label, y, active, colour, height, show_count=False):
        fig.label(40, y+6, label, 18, INK, bold=show_count)
        for i in range(k+1):
            x = 220+44*i
            fig.add("rect", x=x-19, y=y-height//2, width=38, height=height, rx=5,
                    fill=colour if i in active else "#192b35", stroke=colour if i in active else GRID)
            fig.label(x, y+6, i, 16, PAPER if i in active else MUTED, "middle", i in active, True)
        if show_count:
            fig.label(944, y+7, len(active), 23, colour, "end", True, True)

    for j, r in enumerate([6, 7, 8]):
        row(f"{triangular(k)+r} twos  (+{r})", 200+46*j, shared(k, r), BLUE, 36, True)
    fig.line(38, 334, 960, 334)
    fig.label(40, 376, "The same 113 twos, grouped by centre", 24, GOLD, bold=True)
    fig.label(40, 410, "Each group keeps seven positions. No position belongs to all nine groups.", 20, INK)
    for j, v in enumerate(reversed(range(9))):
        row(f"Centre {k*k+2*v}", 452+j*36, by_centre(k, 8, v), GOLD, 28)
    fig.label(40, 786, "The centre is 196 plus twice the budget spent repeating existing sizes.", 18, MUTED)
    fig.save("core.svg")


if __name__ == "__main__":
    draw()
