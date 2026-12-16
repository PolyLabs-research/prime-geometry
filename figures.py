"""Draw the README figures with Python 3.10+ and the published verifier."""

from collections import Counter
from itertools import combinations
from math import cos, pi, sin
from pathlib import Path
from xml.etree import ElementTree as ET

from check import cycles, sweep, triangle, turn

OUT = Path(__file__).with_name("figures")
PAPER, INK, MUTED, GRID = "#0c171e", "#f2f7f8", "#adc2cd", "#314651"
BLUE, GOLD, CORAL = "#64d7ef", "#ffd074", "#ff9878"


class Figure:
    def __init__(self, height, title, desc):
        self.root = ET.Element("svg", xmlns="http://www.w3.org/2000/svg",
                               width="1000", height=str(height), viewBox=f"0 0 1000 {height}",
                               role="img", **{"aria-labelledby": "title desc"})
        self.add("title", id="title").text = title
        self.add("desc", id="desc").text = desc
        self.add("rect", width=1000, height=height, rx=18, fill=PAPER)

    def add(self, tag, **kwargs):
        return ET.SubElement(self.root, tag, {k.replace("_", "-"): str(v) for k, v in kwargs.items()})

    def label(self, x, y, text, size=20, colour=INK, anchor="start", bold=False, mono=False):
        face = "DejaVu Sans Mono, monospace" if mono else "Arial, Helvetica, sans-serif"
        self.add("text", x=x, y=y, font_family=face, font_size=size, fill=colour,
                 text_anchor=anchor, font_weight=700 if bold else 400).text = str(text)

    def line(self, x1, y1, x2, y2, colour=GRID, width=1.5, **attrs):
        self.add("line", x1=x1, y1=y1, x2=x2, y2=y2, stroke=colour, stroke_width=width, **attrs)

    def dot(self, x, y, r, colour, **attrs):
        self.add("circle", cx=x, cy=y, r=r, fill=colour, **attrs)

    def save(self, name):
        OUT.mkdir(exist_ok=True)
        ET.indent(self.root)
        ET.ElementTree(self.root).write(OUT / name, encoding="utf-8", xml_declaration=True)


def walk():
    fig = Figure(402, "Two turns through five pairs",
                 "The walk at 161 is blocked four times. At 163 the alternating choice returns.")
    fig.line(500, 32, 500, 344)
    for left, supply, start in [(0, 2, 0), (500, 3, 21)]:
        moves = {x: turn(x, 5, supply) for x in range(32) if x.bit_count() <= supply}
        back = 2 * cycles(moves).count(2)
        total = sum([11, 17, 29, 41, 59]) + 2 * supply
        fig.label(left + 36, 60, total, 40, bold=True)
        fig.label(left + 466, 56, f"{back} of {len(moves)} starts return", 22,
                  BLUE if back else CORAL, "end", bold=True)

        # Pair 1 is the low bit in the verifier and the leftmost digit in the article.
        states = [start]
        for i in range(10):
            bit, x = 1 << (i % 5), states[-1]
            states.append(x ^ bit if x & bit or x.bit_count() < supply else x)
        assert states[5] == moves[start] and states[10] == moves[moves[start]]
        points = [(left + 66 + 38 * t, 274 - 50 * x.bit_count()) for t, x in enumerate(states)]
        for turn_number in [1, 2]:
            fig.label(left + 161 + 190 * (turn_number - 1), 99, f"Turn {turn_number}", 19, MUTED, "middle")
        for h in range(4):
            y = 274 - 50 * h
            fig.label(left + 32, y + 6, h, 18, MUTED, "middle", mono=True)
            fig.line(left + 66, y, left + 446, y)
        fig.line(left + 256, 111, left + 256, 285, MUTED, 1, stroke_dasharray="3 6")
        y = 274 - 50 * supply
        fig.line(left + 50, y, left + 462, y, GOLD, 2, stroke_dasharray="6 6")
        for a, b in zip(points, points[1:]):
            fig.line(*a, *b, BLUE if a[1] != b[1] else CORAL, 4)
        for t, (x, y) in enumerate(points):
            if t and states[t] == states[t - 1]:
                fig.dot(x, y, 10, PAPER)
                for k in (-6, 6):
                    fig.line(x - 6, y - k, x + 6, y + k, CORAL, 4)
            else:
                fig.dot(x, y, 6, BLUE)
            if t in (0, 5, 10):
                fig.dot(x, y, 12, "none", stroke=INK, stroke_width=2)
                fig.label(x, 309, ("Start", "After 1", "After 2")[t // 5], 18, MUTED, "middle")
                fig.label(x, 341, f"{states[t]:05b}"[::-1], 20, INK, "middle", mono=True)
    fig.label(500, 382, "Height counts upper primes. A cross marks a blocked visit. The dashed line is the limit.", 19, MUTED, "middle")
    fig.save("two-turns.svg")


def petersen():
    fig = Figure(436, "The Petersen graph on the top layer at 161",
                 "Each label names the two upper positions. The neighbours of 12 are 34, 35 and 45.")
    # The outer pentagon and inner star use the same cyclic order as the online figure.
    labels = ["12", "34", "15", "23", "45", "35", "25", "24", "14", "13"]
    points = {}
    for i, label in enumerate(labels):
        r, angle = (195 if i < 5 else 95), 2 * pi * i / 5
        points[label] = (round(248 + r * sin(angle)), round(238 - r * cos(angle)))
    edges = [(a, b) for a, b in combinations(labels, 2) if set(a).isdisjoint(b)]
    assert len(edges) == 15 and all(sum(v in edge for edge in edges) == 3 for v in labels)
    neighbours = {b for a, b in edges if a == "12"}
    for a, b in edges:
        fig.line(*points[a], *points[b], GOLD if a == "12" else "#75909f", 5 if a == "12" else 2.5)
    for name, (x, y) in points.items():
        fig.dot(x, y, 27, BLUE if name == "12" else PAPER, stroke=BLUE, stroke_width=2)
        if name in neighbours:
            fig.dot(x, y, 22, "none", stroke=BLUE, stroke_width=1.5)
        fig.label(x, y + 7, name, 21, PAPER if name == "12" else INK, "middle", mono=True)

    fig.label(526, 76, "One label, three neighbours", 30, bold=True)
    fig.label(526, 121, "Start with positions 1 and 2 high.", 23, MUTED)
    fig.label(526, 161, "11000", 26, BLUE, mono=True)
    for x, heading in [(526, "Multiply by"), (715, "Reach"), (850, "Bits")]:
        fig.label(x, 221, heading, 19, MUTED)
    for i, sign in enumerate("345"):
        y = 266 + 55 * i
        target = "".join(d for d in "345" if d != sign)
        assert target in neighbours
        fig.line(526, y - 32, 951, y - 32)
        fig.label(526, y, f"Sign {sign}", 23)
        fig.label(715, y, target, 23, GOLD, mono=True)
        fig.label(850, y, "".join(str(int(d in target)) for d in "12345"), 23, INK, mono=True)
    fig.save("petersen.svg")


def chains():
    fig = Figure(367, "Two pieces moving along a chain",
                 "Nine links give one 30-cycle. Fifteen links give cycles of 22, 24 and 26 turns.")
    fig.line(500, 30, 500, 338)
    for left, links in [(0, 9), (500, 15)]:
        positions = {}
        for i in range(links // 2 + 1):
            for j in range(i, links - i + 1):
                if (i, j) in positions:
                    continue
                path = [(i, j)]
                while (nxt := sweep(path[-1], links)) != path[0]:
                    assert nxt not in path
                    path.append(nxt)
                positions.update(dict.fromkeys(path, len(path)))
        lengths = triangle(links)
        assert Counter(positions.values()) == Counter(k for k in lengths for _ in range(k))
        fig.label(left + 36, 56, f"{links} links", 30, bold=True)
        fig.label(left + 464, 54, f"{len(positions)} positions", 22, MUTED, "end")
        gap = 414 / links
        for i in range(links // 2 + 1):
            y = round(270 - gap * i)
            fig.line(round(left + 43 + gap * i), y, round(left + 457 - gap * i), y, GRID, 1)
        for (i, j), length in positions.items():
            symbol(fig, round(left + 43 + gap * j), round(270 - gap * i), length)
        for idx, length in enumerate(lengths):
            x = left + (165 if len(lengths) == 1 else 42 + idx * 145)
            symbol(fig, x, 326, length)
            fig.label(x + 19, 333, f"{length} turns", 21)
    fig.save("chains.svg")


def symbol(fig, x, y, length):
    if length == 22:
        fig.add("rect", x=x - 8, y=y - 8, width=16, height=16, fill=CORAL)
    elif length == 26:
        fig.add("path", d=f"M{x} {y-11}l11 11-11 11-11-11z", fill=GOLD)
    else:
        fig.dot(x, y, 8, BLUE)


if __name__ == "__main__":
    walk()
    petersen()
    chains()
