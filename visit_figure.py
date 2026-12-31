"""Draw turn boundaries on the actual single-visit cycles, with no predicted lengths."""

from math import cos, gcd, pi, sin

from check import turn
from cycle_spectrum import multiset_word, visit
from partitions import partition, energy
from figures import BLUE, GOLD, GRID, INK, MUTED, PAPER, Figure


def path(n):
    states = [2]  # second pair high, the first pair is the low bit
    x = visit(states[0], n, 3)
    while x != states[0]:
        assert x not in states
        states.append(x)
        x = visit(x, n, 3)
    landed = {0}
    x = turn(states[0], n, 3)
    while x != states[0]:
        position = states.index(x)
        assert position == n * len(landed) % len(states) and position not in landed
        landed.add(position)
        x = turn(x, n, 3)
    return len(states), landed


def point(cx, cy, r, angle):
    return round(cx + r * sin(angle), 3), round(cy - r * cos(angle), 3)


def draw():
    fig = Figure(566, "Why adding a pair cuts the wait from 38 turns to 13",
                 "Each dot is a word read with the next pair first. From 0100000 a turn "
                 "advances seven places among 38 words, reaching all 38. From 01000000 "
                 "a turn advances eight among 52, landing on every fourth word.")
    fig.label(500, 47, "When does the second pair stand alone again?", 30, INK, "middle", True)
    fig.label(500, 83, "Three twos at the all-low start. Each dot is one visit apart.", 21, MUTED, "middle")
    fig.line(500, 115, 500, 490)
    for n, cx, colour in [(7, 250, BLUE), (8, 750, GOLD)]:
        size, reached = path(n)
        cy, r = 313, 140
        fig.label(cx, 137, f"{n} pairs   ·   {size} visits", 25, colour, "middle", True)
        fig.dot(cx, cy, r, "none", stroke=GRID, stroke_width=2)
        for i in range(size):
            x, y = point(cx, cy, r, i * 2 * pi / size)
            if i in reached:
                fig.dot(x, y, 6, colour)
            else:
                fig.dot(x, y, 4, PAPER, stroke=MUTED, stroke_width=1.5)
        fig.dot(cx, cy-r, 11, "none", stroke=INK, stroke_width=2)
        # Show the first whole turn. Draw its arc outside the sequence of dots.
        a = 2 * pi * n / size
        start = point(cx, cy, r+18, .065)
        end = point(cx, cy, r+18, a)
        fig.add("path", d=f"M{start[0]} {start[1]} A158 158 0 0 1 {end[0]} {end[1]}",
                stroke=colour, stroke_width=2.8, fill="none")
        tip = point(cx, cy, r+18, a+.022)
        left = point(cx, cy, r+11, a-.06)
        right = point(cx, cy, r+25, a-.06)
        fig.add("polygon", points=" ".join(f"{x},{y}" for x, y in [left, right, tip]), fill=colour)
        fig.label(cx, cy-41, f"Jump {n} places", 19, MUTED, "middle")
        fig.label(cx, cy+11, str(len(reached)), 53, colour, "middle", True)
        fig.label(cx, cy+47, "turns to return", 21, INK, "middle")
        groups = size // len(reached)
        noun = "One cycle" if groups == 1 else f"{groups} cycles"
        caption = f"{noun} of {len(reached)}"
        fig.label(cx, 498, caption, 24, INK, "middle", True)
    fig.dot(174, 538, 6, BLUE)
    fig.dot(193, 538, 6, GOLD)
    fig.label(212, 544, "Reached at the end of a turn", 18, MUTED)
    fig.dot(549, 538, 5, PAPER, stroke=MUTED, stroke_width=1.5)
    fig.label(567, 544, "Reached only between turns", 18, MUTED)
    fig.save("visit-rings.svg")


def multiset_stops():
    """Read the labels and count the visits from one checkpoint to the next."""
    x = start = multiset_word((0, 0, 3))
    forbidden = 3 | (1 << 11)
    while True:
        indices = [i for i in range(12) if x & (1 << i)]
        labels = [i - 2*t for t, i in enumerate(indices, 1)]
        cost = 0
        while True:
            x = visit(x, 12, 6)
            cost += 1
            if x.bit_count() == 3 and not (x & forbidden or x & (x >> 1)):
                break
        assert x == multiset_word(sorted((y - 2) % 5 for y in labels))
        assert cost == 15 + 2 * sum(y < 2 for y in labels)
        yield labels, cost
        if x == start:
            return


def draw_marks():
    stops = list(multiset_stops())
    assert len(stops) == 5
    fig = Figure(464, "How three marks return after 87 visits",
                 "At twelve pairs and six twos, pairs 3, 5 and 10 give labels 0, 0 and 3. "
                 "Subtract two at each stop. Two, one, two, zero and one marks wrap, "
                 "giving successive waits of 19, 17, 19, 15 and 17 visits.")
    fig.label(500, 46, "Five stops on the way back to pairs 3, 5 and 10", 30, INK, "middle", True)
    fig.label(500, 83, "Move every mark back two places. Marks at 0 or 1 wrap around.", 21, MUTED, "middle")
    for index, (labels, cost) in enumerate(stops):
        cx, cy = 116 + 192 * index, 201
        fig.dot(cx, cy, 54, "none", stroke=GRID, stroke_width=2)
        for j in range(5):
            angle = 2 * pi * j / 5
            x, y = point(cx, cy, 54, angle)
            lx, ly = point(cx, cy, 81, angle)
            colour = GOLD if j < 2 else BLUE
            count = labels.count(j)
            fig.label(lx, ly + 6, j, 18, colour if count else MUTED, "middle", True)
            fig.dot(x, y, 14, PAPER, stroke=colour if count else GRID, stroke_width=1.75)
            for k in range(count):
                fig.dot(x + (2*k - count + 1)*6, y, 5 if count == 2 else 6, colour)
        if index < 4:
            for dy in (-7, 7):
                fig.line(cx + 92, cy + dy, cx + 100, cy, MUTED, 2)
        fig.label(cx, 317, ", ".join(map(str, labels)), 22, INK, "middle", True)
        fig.label(cx, 349, f"{cost} visits", 20, BLUE, "middle")
    fig.line(43, 372, 957, 372)
    fig.label(500, 404, "Each step takes 15 visits plus two for every gold mark.", 20, MUTED, "middle")
    size = sum(cost for _, cost in stops)
    turns = size // gcd(size, 12)
    circuits = 12 * turns // size
    fig.label(500, 440, f"One circuit takes {size} visits. At 12 visits per turn, "
              f"{circuits} circuits take {turns} turns.", 22, INK, "middle", True)
    fig.save("multiset.svg")


def draw_partition():
    fig = Figure(422, "Two pairs become a triple and a single",
                 "After eight visits, 0001101100000 becomes 0000011100100. "
                 "Both have three free twos. Their pickup totals are 3, 5, 7, "
                 "so columns of heights 3, 2, 2 give the partition 3 + 3 + 1.")
    fig.label(500, 46, "What stays the same when the runs change?", 30, INK, "middle", True)
    fig.label(500, 82, "Thirteen pairs with seven twos in the all-low sum", 21, MUTED, "middle")
    fig.line(594, 110, 594, 385)
    start = int("0001101100000"[::-1], 2)
    end = start
    for _ in range(8):
        end = visit(end, 13, 7)
    for word, y, label in [(start, 144, "Start   ·   Two pairs"), (end, 266, "Eight visits later   ·   A triple and a single")]:
        fig.label(307, y, label, 22, INK, "middle", True)
        for j in range(13):
            x = 61 + 41*j
            bit = (word >> j) & 1
            fig.add("rect", x=x-18, y=y+19, width=36, height=45, rx=7,
                    fill=BLUE if bit else PAPER, stroke=BLUE if bit else GRID, stroke_width=2)
            fig.label(x, y+50, bit, 23, PAPER if bit else MUTED, "middle", True, mono=True)
        assert partition(word, 13, 7) == (3, 3, 1)
    fig.label(307, 379, "Four high choices and three free twos each time", 20, MUTED, "middle")
    fig.label(790, 144, "Shared partition", 22, INK, "middle", True)
    prev = 0
    for k in range(1, 4):
        total = energy(start, 13, 7, k)
        assert total == energy(end, 13, 7, k)
        for j in range(total - prev):
            fig.add("rect", x=696+51*(k-1), y=167+51*j, width=45, height=45,
                    rx=6, fill=GOLD)
        prev = total
    for i, length in enumerate(partition(start, 13, 7)):
        fig.label(870, 198+51*i, length, 24, GOLD, "middle", True)
    fig.label(790, 379, "3 + 3 + 1 = 7", 25, GOLD, "middle", True)
    fig.save("partition.svg")


if __name__ == "__main__":
    draw()
    draw_marks()
    draw_partition()
