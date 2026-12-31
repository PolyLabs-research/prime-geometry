"""Draw the 161 examples using the public verifier and ring rule."""

from math import cos, pi, sin

from check import turn
from figures import BLUE, CORAL, GOLD, GRID, INK, MUTED, PAPER, Figure
from short_returns import encode, ring_window, two_ring, word


def draw():
    fig = Figure(600, "The 16 starts at 161",
                 "Three clockwise rings show the visible five choices and the hidden supply. "
                 "The 16 distinct starts fall into three cycles of lengths 3, 6 and 7.")
    fig.label(32, 50, "The 16 starts at 161", 32, bold=True)
    fig.label(968, 48, "Read clockwise from the top. Dashed places hold spare twos.",
              18, MUTED, "end")
    seen = set()
    rows = [("00100", "Opposite", BLUE), ("01000", "Separated", GOLD),
            ("00000", "Adjacent", CORAL)]
    for j, (seed, name, colour) in enumerate(rows):
        x = encode(seed)
        ring = two_ring(5, x)
        orbit = []
        while x not in seen:
            assert x == ring_window(ring, 5 * len(orbit), 5)
            seen.add(x)
            orbit.append(x)
            x = turn(x, 5, 2)
        assert x == orbit[0]
        cy = 160 + j * 170
        fig.line(30, cy - 85, 970, cy - 85)
        fig.dot(100, cy, 52, "none", stroke=GRID, stroke_width=3)
        for i, bit in enumerate(ring):
            angle = 2 * pi * i / len(ring)
            cx, y = 100 + 52 * sin(angle), cy - 52 * cos(angle)
            dashed = {"stroke_dasharray": "5 3"} if i >= 5 else {}
            fig.dot(cx, y, 16, PAPER, stroke=colour if bit == "1" else MUTED,
                    stroke_width=2, **dashed)
            if bit == "1":
                fig.dot(cx, y, 12, colour)
            fig.label(cx, y + 6, bit, 17, PAPER if bit == "1" else INK,
                      "middle", bold=True, mono=True)
        fig.label(202, cy - 36, name, 23, colour, bold=True)
        spaces = len(ring) - 5
        step = "one place" if spaces == 1 else "two places"
        fig.label(362, cy - 36, f"Rotate {step} clockwise per turn", 18, MUTED)
        fig.label(966, cy - 36, f"{len(orbit)} turns", 23, colour, "end", bold=True)
        for t, state in enumerate(orbit):
            centre = 244 + 112 * t
            fig.label(centre, cy + 11, word(state, 5), 25, INK, "middle", mono=True)
            if t + 1 < len(orbit):
                fig.line(centre + 44, cy + 2, centre + 65, cy + 2, colour, 2)
                fig.add("path", d=f"M{centre+59} {cy-3}l6 5-6 5",
                        stroke=colour, stroke_width=2, fill="none")
        fig.add("path", d=f"M{centre} {cy+23} v6 q0 10 -10 10 H254 q-10 0 -10 -10 v-6 m-5 6 l5 -6 5 6",
                stroke=colour, stroke_width=2, fill="none", stroke_linejoin="round")
    assert seen == {s for s in range(32) if s.bit_count() <= 2}
    fig.save("three-cycles.svg")


def switch():
    fig = Figure(436, "Five primes, two return times",
                 "The same five primes sum to 161. Pair 5 with 3 and the alternating "
                 "ring returns after two turns. Pair 5 with 7 and it takes six.")
    fig.label(500, 56, "5 + 11 + 31 + 41 + 73 = 161", 36, INK, "middle", bold=True)
    fig.label(500, 96, "Choose the partner of 5. Keep every starting prime in place.",
              22, MUTED, "middle")
    fig.line(500, 126, 500, 359)
    for left, pair, ring, colour in [(0, (3, 5), "101010", BLUE),
                                    (500, (5, 7), "001010", GOLD)]:
        lows = (pair[0], 11, 29, 41, 71)
        assert [low + 2 * int(bit) for low, bit in zip(lows, ring[:5])] == [5, 11, 31, 41, 73]
        b = ring.count("1")
        x = encode(ring[:5])
        step = 0
        while True:
            step += 1
            x = turn(x, 5, b)
            assert x == ring_window(ring, -step, 5)
            if x == encode(ring[:5]):
                break
        middle = left + 139
        fig.dot(middle, 244, 82, "none", stroke=GRID, stroke_width=4)
        for i, bit in enumerate(ring):
            angle = 2 * pi * i / len(ring)
            cx, cy = middle + 82 * sin(angle), 244 - 82 * cos(angle)
            dashed = {"stroke_dasharray": "6 4"} if i == 5 else {}
            fig.dot(cx, cy, 22, colour if bit == "1" else PAPER,
                    stroke=colour if i == 0 else MUTED if bit == "0" else colour,
                    stroke_width=2, **dashed)
            if not i:
                fig.dot(cx, cy, 29, "none", stroke=colour, stroke_width=2)
            fig.label(cx, cy + 8, bit, 24, PAPER if bit == "1" else INK,
                      "middle", bold=True, mono=True)
        fig.label(left + 267, 188, f"Pair {pair}", 26, colour, bold=True)
        role = "upper" if ring[0] == "1" else "lower"
        fig.label(left + 267, 227, f"5 is the {role} choice", 20, MUTED)
        fig.label(left + 267, 278, f"{step} turns", 34, INK, bold=True)
        fig.label(left + 267, 312, "to return", 21, MUTED)
    fig.line(32, 371, 968, 371)
    fig.label(500, 411, "Rotate one place clockwise per turn. The dashed place holds a spare two when filled.",
              20, MUTED, "middle")
    fig.save("partner-of-five.svg")


if __name__ == "__main__":
    draw()
    switch()
