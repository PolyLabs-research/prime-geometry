"""Show the positive strips and the paired quotient intervals at N = 144."""

from figures import BLUE, CORAL, GOLD, GRID, INK, MUTED, PAPER, Figure
from strip_checks import errors, pair


def draw():
    n = 144
    e = errors(n)
    fig = Figure(655, "Four positive strips and the rows that remain at height 144",
                 "Square strips eight to eleven have total excess 10.864. At 144, "
                 "paired bands remain only in the lower third. The three leading "
                 "pairs compare rows 29–36 with 37–48, 17–18 with 19–20, and 12 with 13.")
    fig.label(40, 52, "Four strips grow faster than the line", 33, bold=True)
    fig.label(40, 88, "Each strip runs from one square height to the next. The bars show excess growth.", 21, MUTED)
    for m in range(8, 12):
        y = 126 + 38*(m-8)
        value = e[(m+1)**2]-e[m*m]
        fig.label(166, y+7, f"{m*m} → {(m+1)**2}", 19, MUTED, "end", mono=True)
        fig.add("rect", x=185, y=y-10, width=round(68*value, 2), height=20, fill=BLUE, rx=3)
        fig.label(round(198+68*value, 2), y+7, f"+{value:.3f}", 19, BLUE, bold=True, mono=True)
    fig.line(725, 112, 725, 255)
    fig.label(844, 163, "Total excess", 20, MUTED, "middle")
    fig.label(844, 213, f"+{e[144]-e[64]:.3f}", 35, GOLD, "middle", True, True)
    fig.line(40, 281, 960, 281)
    fig.label(40, 327, "Which rows still need a bound at height 144?", 28, bold=True)
    fig.label(40, 362, "Rows 49–144 are accounted for. Here are the first 48, grouped by the quotient 144 ÷ j.", 20, MUTED)
    for j in range(1, 49):
        x = 52 + (j-1)*19
        q = n//j
        colour = (BLUE, GRID, GRID, CORAL)[q % 4]
        fig.add("rect", x=x-8, y=392, width=16, height=36, rx=2, fill=colour)
        if q % 4 in (0, 3):
            fig.label(x, 416, "+" if q % 4 == 0 else "−", 16, PAPER, "middle", True)
        if j in (1, 6, 12, 18, 24, 29, 36, 42, 48):
            fig.label(x, 451, j, 16, MUTED, "middle", mono=True)
    fig.label(44, 492, "First three pairs", 21, INK, bold=True)
    fig.label(318, 492, "Add these rows", 18, BLUE, "middle", True)
    fig.label(567, 492, "Subtract these rows", 18, CORAL, "middle", True)
    fig.label(935, 492, "Net change", 18, GOLD, "end", True)
    for r in range(1, 4):
        a, b, c = (n//d for d in (4*r+1, 4*r, 4*r-1))
        y = 535 + 41*(r-1)
        fig.line(42, y-27, 958, y-27)
        fig.label(44, y, f"Pair {r}", 19, MUTED)
        for x, left, right, colour in [(318, a+1, b, BLUE), (567, b+1, c, CORAL)]:
            text = left if left == right else f"{left}–{right}"
            fig.label(x, y, text, 20, colour, "middle", mono=True)
        fig.label(935, y, f"{pair(e, n, r):+.3f}", 20, GOLD, "end", True, True)
    fig.save("strip-pairs.svg")


if __name__ == "__main__":
    draw()
