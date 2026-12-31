"""Why three four-centre blocks with identical overlap give different answers."""

from figures import BLUE, CORAL, GOLD, GRID, INK, MUTED, PAPER, Figure
from overlap import Case


def draw():
    case = Case(26)
    fig = Figure(770, "One shared position at every step",
                 "At 26 twos each of the six centres shares one index with its neighbour. "
                 "Centres 36 through 42 lose a factor of three. The two other blocks of "
                 "four centres retain their full periods.")
    fig.label(38, 53, "Does overlap preserve the full period?", 35, bold=True)
    fig.label(40, 92, "At 26 twos the 36 candidates split into six groups. Each group shares two square positions.", 20, MUTED)
    fig.line(40, 115, 960, 115)

    def cell(x, y, value, active, colour, w=42, h=31):
        fig.add("rect", x=x-w/2, y=y-h/2, width=w, height=h, rx=5,
                fill=colour if active else "#192b35", stroke=colour if active else GRID)
        fig.label(x, y+6, value, 17, PAPER if active else MUTED, "middle", active, True)

    for v in range(6):
        y = 154+40*v
        group = case.centres(v, v)
        core = set.intersection(*(case.indices[i] for i in group))
        fig.label(40, y+6, f"Centre {36+2*v}", 18, GOLD if v == 3 else INK, bold=True)
        for i in range(7):
            cell(170+49*i, y, i, i in core, GOLD if v == 3 else BLUE)
    fig.line(513, 138, 513, 373)
    fig.label(545, 161, "Each step shares one position", 22, BLUE, bold=True)
    fig.label(545, 198, "Centres 36 and 38 share position 5.", 19)
    fig.label(545, 227, "Centres 38 and 40 share position 4.", 19)
    fig.label(545, 256, "The pattern continues down to 1.", 19)
    fig.label(545, 304, "The changing candidate", 22, GOLD, bold=True)
    fig.label(545, 337, "It belongs to centre 42. Its own positions", 19)
    fig.label(545, 365, "1 to 5 meet every group in the chain.", 19)

    fig.line(40, 401, 960, 401)
    fig.label(40, 445, "Move a block of four centres along the chain", 26, bold=True)
    fig.label(40, 479, "In each block, can the changing candidate beat all its rivals at the same width?", 20, MUTED)
    fig.label(40, 524, "Centres included", 17, MUTED, bold=True)
    fig.label(635, 524, "Best ratio", 17, MUTED, "end", True)
    fig.label(704, 524, "Winning formula", 17, MUTED, bold=True)
    for a in range(3):
        y = 558+51*a
        result = case.compare(case.centres(a, a+3))
        colour = BLUE if result.ratio > 1 else CORAL
        for v in range(6):
            cell(73+73*v, y, 36+2*v, a <= v <= a+3, colour, 64, 38)
        fig.label(635, y+7, str(result.ratio), 21, colour, "end", True, True)
        fig.label(704, y+7, "Full period" if result.ratio > 1 else "Loses a factor of 3",
                  21, colour, bold=True)
    fig.line(40, 699, 960, 699)
    fig.label(40, 729, "The ratio compares the smallest rival divisor with the changing candidate’s divisor on its cheaper side.", 18, MUTED)
    fig.label(40, 753, "Above 1 the candidate can win. Below 1 a rival always beats it.", 18, MUTED)
    fig.save("overlap.svg")


if __name__ == "__main__":
    draw()
