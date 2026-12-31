"""Draw the budget-nine reduction and the staircase calculation at ten."""

from figures import BLUE, GOLD, GRID, INK, MUTED, PAPER, Figure
from periods import contenders, predict, staircase_period


def draw():
    fig = Figure(674, "Which formulas still matter at the finish?",
                 "The shortest formula period is 360,360 at eight and nine twos. "
                 "At nine, combining all ten cubic candidates overestimates the repeat "
                 "by a factor of seven. At ten only one quartic remains and its period is 720.")
    fig.label(38, 54, "How can a larger budget shorten the repeat?", 33, INK, bold=True)
    fig.label(38, 91, "The last column counts how many more pairs bring back the same formula.", 21, MUTED)
    for x, label in [(44, "Twos"), (219, "Candidates"), (514, "All formulas together"), (936, "Winning formula")]:
        fig.label(x, 142, label, 18, MUTED, "start" if x == 44 else "end", True)
    fig.line(42, 158, 955, 158)
    for i, b in enumerate((8, 9, 10)):
        info = predict(b)
        y = 198 + 57*i
        colour = GOLD if i == 1 else BLUE
        for x, v in [(44,b), (219,len(contenders(b))), (514,info.joint), (936,info.period)]:
            fig.label(x, y, f"{v:,}", 25, colour if x == 936 else INK,
                      "start" if x == 44 else "end", True, True)
        fig.line(554, y-9, 707, y-9, GRID)
        if b == 9:
            fig.add("rect", x=594, y=y-28, width=75, height=36, rx=8, fill="#453514")
            fig.label(631, y-2, "÷ 7", 22, GOLD, "middle", True)
        fig.add("path", d=f"M699 {y-14}l9 5-9 5", stroke=MUTED, fill="none", stroke_width=2)
    fig.label(42, 358, "At nine, two candidates need an extra factor of seven only where they lose.", 21, GOLD)
    fig.line(42, 392, 955, 392)
    fig.label(42, 435, "Ten twos give a shortcut", 26, INK, bold=True)
    fig.label(42, 471, "The only quartic partition is 4 + 3 + 2 + 1. Write the squares from 0² to 4².", 21, MUTED)
    for j in range(5):
        x = 75 + j*81
        fig.add("rect", x=x-32, y=502, width=64, height=60, rx=8, fill="#153641", stroke=BLUE)
        fig.label(x, 541, j*j, 27, BLUE, "middle", True, True)
    fig.label(42, 605, "Take differences between squares", 19, MUTED)
    fig.label(42, 632, "that are at least two places apart.", 19, MUTED)
    fig.line(464, 494, 464, 634)
    differences = sorted(i*i-j*j for i in range(2,5) for j in range(i-1))
    fig.label(507, 520, "Six differences", 19, MUTED)
    fig.label(507, 558, ", ".join(map(str, differences)), 25, INK, bold=True, mono=True)
    fig.label(507, 613, "Least common multiple", 20, MUTED)
    fig.label(942, 618, staircase_period(4), 42, BLUE, "end", True, True)
    fig.save("periods.svg")


if __name__ == "__main__":
    draw()
