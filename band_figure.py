"""Show why a matching residue can force a divisor change. See BAND.md."""

from divisor_periods import prime_part
from figures import BLUE, GOLD, GRID, INK, MUTED, PAPER, Figure
from periods import contenders


def draw():
    x, y = contenders(107)[:2]
    fig = Figure(518, "One match or two?",
                 "At budget 107 take width 199 modulo 19. Candidate X can omit its only "
                 "match at 180. Candidate Y matches both 199 and 180, four positions "
                 "apart. At least one survives every omission of neighbours.")
    fig.label(36, 54, "One match can be skipped. Two can force a cost.", 32, bold=True)
    fig.label(36, 93, "107 twos  ·  14 distinct part sizes  ·  Width congruent to 199 modulo 19", 20, MUTED)
    fig.line(36, 119, 962, 119)
    fig.label(36, 158, "First seven offsets", 19, MUTED, bold=True)
    fig.label(948, 158, "19-part of divisor", 19, MUTED, "end", True)
    for row, (name, f, colour) in enumerate((("X", x, BLUE), ("Y", y, GOLD))):
        cy = 217 + 96*row
        fig.label(38, cy+8, name, 25, colour, bold=True)
        hits = [j for j, z in enumerate(f.offsets) if (199-z) % 19 == 0]
        assert hits == ([4] if row == 0 else [0, 4])
        for i, a in enumerate(f.offsets[:7]):
            cx = 123+89*i
            hit = i in hits
            fig.add("rect", x=cx-39, y=cy-26, width=78, height=52, rx=7,
                    fill=colour if hit else "#192b35", stroke=colour if hit else GRID)
            fig.label(cx, cy+8, a, 22, PAPER if hit else INK, "middle", True, True)
        fig.label(735, cy+6, "…", 24, MUTED, "middle")
        fig.label(893, cy+11, prime_part(f.divisor(199), 19), 36, colour, "middle", True, True)
    fig.line(36, 369, 962, 369)
    fig.label(36, 411, "Omit the first offset or two neighbours. Highlighted offsets match the width.", 21, INK)
    fig.label(36, 450, "X can omit 180. Y must keep 199 or 180, so every product carries a factor of 19.", 20, MUTED)
    fig.label(36, 485, "This is one local comparison. The other primes still contribute to the winner.", 20, MUTED)
    fig.save("band.svg")


if __name__ == "__main__":
    draw()
