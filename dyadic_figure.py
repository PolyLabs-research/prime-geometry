"""Draw the proved cutoff and the finite block maxima in dyadic-blocks.csv."""

from csv import DictReader
from math import log

from dyadic_checks import LAST, SCALE, TABLE
from figures import BLUE, GOLD, GRID, INK, MUTED, PAPER, Figure


def draw():
    with TABLE.open() as f:
        rows = [row for row in DictReader(f) if row["blocks"] == "early"]
    starts = sorted({int(row["R"]) for row in rows})
    maxima = {}
    for row in rows:
        low, high = (int(row[side+"_billionths"])/SCALE for side in ("lo", "hi"))
        assert f"{low:.3f}" == f"{high:.3f}"
        maxima[row["source"], int(row["R"])] = (low+high)/2
    total = LAST//4
    keep = sum(r*log(LAST)**2 < LAST for r in range(1, total+1))
    fig = Figure(728, "How many pairs still need a bound?",
                 f"At m = {LAST:,}, {keep} of {total:,} pairs remain in the signed sum. "
                 "The bars show the largest normalized second moments over early blocks. "
                 "Both series peak in the block starting at pair 2.")
    fig.label(40, 54, f"From {total:,} pairs down to {keep}", 35, bold=True)
    fig.label(40, 92, f"At m = {LAST:,}, the signed sum needs an estimate only up to pair {keep}.", 21, MUTED)
    cut = round(920*keep/total, 2)
    fig.add("rect", x=40, y=119, width=cut, height=30, fill=BLUE, rx=3)
    fig.add("rect", x=43+cut, y=119, width=917-cut, height=30, fill=GRID, rx=3)
    fig.label(40, 181, f"Pairs 1–{keep}", 20, BLUE, bold=True)
    fig.label(960, 181, f"Lean bounds the remaining {total-keep:,} together", 20, INK, "end")
    start = starts[-1]
    end = min(2*start-1, total)
    zoom = round(640*(keep-start+1)/(end-start+1), 2)
    fig.label(40, 239, "Last early block", 20, INK, bold=True)
    fig.add("rect", x=320, y=211, width=zoom, height=41, rx=3, fill=BLUE)
    fig.add("rect", x=323+zoom, y=211, width=637-zoom, height=41, rx=3, fill=GRID)
    fig.label(320+zoom/2, 238, f"{start}–{keep} kept", 18, PAPER, "middle", True)
    fig.label(640+zoom/2, 238, f"{keep+1}–{end} covered by the tail bound", 18, INK, "middle")
    fig.line(40, 276, 960, 276)
    fig.label(40, 322, "How large can one early block get?", 29, bold=True)
    fig.label(40, 359, f"Largest weighted sum of squares divided by m² log² m, for 4 ≤ m ≤ {LAST:,}.", 20, MUTED)
    series = [("staircase", BLUE, "Staircase LCM"), ("primes", GOLD, "Primes alone")]
    for i, (_, colour, name) in enumerate(series):
        x = 42 + 215*i
        fig.add("rect", x=x, y=383, width=17, height=17, fill=colour, rx=2)
        fig.label(x+28, 398, name, 18, colour, bold=True)
    fig.label(960, 398, "Each bar has its own maximizing m.", 17, MUTED, "end")
    baseline = 638
    for tick in (0, .05, .1, .15, .2):
        y = baseline - 975*tick
        fig.line(89, y, 961, y)
        fig.label(74, y+6, f"{tick:.2f}", 15, MUTED, "end", mono=True)
    for i, start in enumerate(starts):
        x = 144 + 109*i
        for j, (source, colour, _) in enumerate(series):
            value = maxima[source, start]
            height = round(975*value, 2)
            cx = x + (2*j-1)*25
            fig.add("rect", x=cx-19, y=baseline-height, width=38, height=height, fill=colour, rx=3)
            fig.label(cx, baseline-height-8, f"{value:.3f}", 14, colour, "middle", True, True)
        fig.label(x, baseline+29, start, 18, INK, "middle", True, True)
    fig.label(525, 705, "First pair in the block, R", 19, MUTED, "middle")
    fig.save("dyadic-blocks.svg")


if __name__ == "__main__":
    draw()
