"""Draw the two different repeat lengths for seven spare twos."""

from collections import Counter

from figures import BLUE, GOLD, GRID, INK, MUTED, PAPER, Figure
from quasi import analyse


def draw():
    law = analyse(7)
    counts = Counter(i for i, _ in law.branches)
    fig = Figure(608, "Seven twos. The winner repeats before its divisor.",
                 "The winners from 35 to 53 pairs return in the same order from "
                 "1,135 to 1,153. At 44 pairs the winning cubic is divided by eight. "
                 "At 1,144 pairs the same cubic is divided by sixteen.")
    fig.label(38, 51, "The winner repeats before its divisor", 34, INK, bold=True)
    fig.label(38, 87, "Seven twos. Each tile shows which cubic wins and the number we divide it by.", 21, MUTED)
    for x, i in [(39, 0), (258, 1)]:
        fig.add("rect", x=x, y=112, width=21, height=21, rx=10 if i else 2, fill=(BLUE, GOLD)[i])
        fig.label(x+33, 130, " + ".join(map(str, law.families[i].parts)), 21, (BLUE, GOLD)[i], bold=True)
    fig.label(961, 130, "Pairs above · Divisor inside", 17, MUTED, "end")
    for row in range(2):
        y = 196 + row*111
        for j in range(19):
            n = 35 + row*1100 + j
            i, d = law.branches[n]
            x = 68 + 48*j
            fig.label(x, y-13, n, 15, INK if j == 9 else MUTED, "middle", j == 9, True)
            fig.add("rect", x=x-20, y=y, width=40, height=40, rx=20 if i else 4, fill=(BLUE, GOLD)[i])
            fig.label(x, y+27, d, 20, PAPER, "middle", True, True)
            if j == 9:
                fig.add("rect", x=x-24, y=y-4, width=48, height=48, rx=6, fill="none",
                        stroke=INK, stroke_width=2)
    fig.line(500, 246, 500, 272, INK, 2, stroke_dasharray="4 4")
    fig.label(38, 395, "Add 1,100 pairs.", 22, INK, bold=True)
    fig.label(222, 395, "Every winning partition repeats. At 44 and 1,144 the divisor changes.", 20, MUTED)
    fig.label(38, 430, "Add 2,200 pairs.", 22, INK, bold=True)
    fig.label(222, 430, "Both the winning partition and its divisor repeat at every width from 21.", 20, MUTED)
    fig.line(38, 461, 962, 461, GRID)
    fig.label(38, 500, "Wins in one full period", 22, INK, bold=True)
    fig.label(961, 500, "14 cubic formulas across 2,200 widths", 19, MUTED, "end")
    width = round(920*counts[0]/len(law.branches))
    for i, x, w, terms, colour in [(0, 38, width, "4 + 2 + 1", BLUE),
                                    (1, 42+width, 920-width, "3 + 2 + 1 + 1", GOLD)]:
        fig.add("rect", x=x, y=522, width=w, height=51, rx=6, fill=colour)
        fig.label(x+w/2, 554, f"{terms}     ·     {counts[i]:,} wins", 21, PAPER, "middle", True)
    fig.save("quasi.svg")


if __name__ == "__main__":
    draw()
