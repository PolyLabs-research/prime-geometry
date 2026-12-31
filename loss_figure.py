"""Illustrate the finite survey and the one-extra-two theorem."""

from csv import DictReader
from pathlib import Path

from figures import Figure, BLUE, GOLD, GRID, INK, MUTED, PAPER
from growth import exponent
from periods import triangular


def draw():
    with Path(__file__).with_name("losses.csv").open() as f:
        results = {int(row["budget"]): int(row["removed"]) for row in DictReader(f)}
    drops = [b for b, factor in results.items() if factor > 1]
    assert drops == [9, 26, 27] and len(results) == 105
    fig = Figure(797, "When does the winning formula repeat sooner?",
                 "The first 105 positive budgets, grouped by triangular number. "
                 "Nine loses a factor of seven. Twenty-six and twenty-seven each lose "
                 "a factor of three. All budgets one above a triangular number keep the full period.")
    fig.label(38, 54, "When does the winning formula repeat sooner?", 32, bold=True)
    fig.label(38, 91, "Each square is a budget. Each row starts at the next triangular number.", 21, MUTED)
    fig.line(38, 116, 962, 116)
    fig.label(39, 154, "Extra twos beyond the triangular number", 18, MUTED, bold=True)
    for j in range(14):
        fig.label(58+j*42, 187, f"+{j}", 15, BLUE if j == 1 else MUTED, "middle", mono=True)
    for b, factor in results.items():
        k = exponent(b)
        j = b-triangular(k)
        x, y = 58+j*42, 218+(k-1)*39
        bg, fg = ("#1b2b35", INK)
        if j == 0:
            bg = GRID
        if j == 1:
            bg, fg = BLUE, PAPER
        if factor > 1:
            bg, fg = GOLD, PAPER
        fig.add("rect", x=x-19, y=y-17, width=38, height=34, fill=bg, rx=5)
        fig.label(x, y+6, b, 17, fg, "middle", j == 1 or factor > 1, True)

    fig.line(648, 147, 648, 746)
    fig.label(682, 177, "Three shorter repeats", 23, GOLD, bold=True)
    for i, b in enumerate(drops):
        y = 225+i*43
        fig.label(682, y, f"{b} twos", 21, bold=True)
        fig.label(956, y, f"divide by {results[b]}", 21, GOLD, "end")
    fig.label(682, 356, "In the other 102 cases, the", 19, MUTED)
    fig.label(682, 382, "winner needs the full period", 19, MUTED)
    fig.label(682, 408, "of the candidates together.", 19, MUTED)
    fig.line(682, 443, 959, 443)
    fig.label(682, 488, "One extra two", 24, BLUE, bold=True)
    fig.label(682, 529, "2, 4, 7, 11, 16, 22, …", 20, BLUE, mono=True)
    fig.label(682, 575, "Every budget in this column", 19, INK)
    fig.label(682, 602, "keeps the full period, even", 19, INK)
    fig.label(682, 629, "beyond the chart.", 19, INK)
    fig.label(682, 681, "Two partitions compete.", 19, MUTED)
    fig.label(682, 708, "Both can win when their", 19, MUTED)
    fig.label(682, 735, "divisors change.", 19, MUTED)
    fig.save("losses.svg")


if __name__ == "__main__":
    draw()
