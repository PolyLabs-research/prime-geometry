"""Generate the staircase error plot from the square differences."""

from figures import BLUE, CORAL, GOLD, GRID, INK, MUTED, Figure
from staircase_checks import ratio


def draw():
    fig = Figure(562, "The staircase error drops below one at height five",
                 "The absolute error divided by the square-root log-squared weight "
                 "is 1.410 at height 4, 0.840 at 5 and 0.772 at 6. All values "
                 "through 25 are plotted. Lean verifies the finite range through 73.")
    fig.label(42, 53, "Does the error ever reach one again?", 33, bold=True)
    fig.label(42, 91, "Each point shows |log Rₖ − 3k| divided by √k (log k)².", 22, MUTED)
    left, baseline = 94, 425
    for level in [0, .5, 1, 1.5]:
        y = baseline - 190*level
        col = GOLD if level == 1 else GRID
        fig.line(left-17, y, 961, y, col, 1.6, stroke_dasharray="7 5" if level == 1 else "none")
        fig.label(left-30, y+6, f"{level:.1f}", 17, GOLD if level == 1 else MUTED, "end", mono=True)
    fig.label(954, 222, "Unit bound", 19, GOLD, "end", True)
    for k in range(4, 26):
        value = ratio(k)
        x = left + (k-4)*40
        y = round(baseline - 190*value, 2)
        col = CORAL if k == 4 else GOLD if k == 5 else BLUE
        fig.line(x, baseline, x, y, col, 3, opacity=.48)
        fig.dot(x, y, 7 if k < 7 else 5, col)
        fig.label(x, baseline+28, k, 16, col if k <= 6 else MUTED, "middle", mono=True)
        if k in (4, 5, 6):
            fig.label(x+14, y + (-6 if k == 5 else 8), f"{value:.3f}", 19, col, bold=True, mono=True)
    fig.label(514, 485, "Staircase height k", 19, MUTED, "middle")
    fig.line(42, 502, 958, 502)
    fig.label(42, 540, "Lean checks heights 5 to 73 directly. Staying below one forever from 5 is equivalent to RH.",
              20, INK)
    fig.save("staircase-error.svg")


if __name__ == "__main__":
    draw()
