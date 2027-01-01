"""Draw the first two intervals and the cancellation of a complex power."""

from math import acos, atan2, cos, log, pi, sin

from divisor_periods import primes_through
from figures import BLUE, CORAL, GOLD, GRID, INK, MUTED, PAPER, Figure


def intervals():
    m = 12
    n = m**2
    a, b, c = (n//d for d in (5, 4, 3))
    primes = list(primes_through(c))
    left = [p for p in primes if a < p <= b]
    right = [p for p in primes if b < p <= c]
    first = 2*sum(map(log, left))
    second = sum(map(log, right))
    main = n/60
    result = first-second
    fig = Figure(393, "One pair of neighbouring intervals at m = 12",
                 "Count the logs of 29 and 31 twice. Subtract the logs of 37, 41, 43 and 47. "
                 "The total is about −1.333, which is 3.733 below the main term.")
    fig.label(40, 53, "One pair of intervals at height 144", 34, bold=True)
    fig.label(40, 90, "Each dot marks a prime. The weight changes at 36, one quarter of 144.", 21, MUTED)

    def x(k):
        return 60+44*(k-a)

    fig.label((x(a)+x(b))/2, 142, "Add each log twice", 21, BLUE, "middle", True)
    fig.label((x(b)+x(c))/2, 142, "Subtract each log once", 21, CORAL, "middle", True)
    for lo, hi, colour in [(a, b, BLUE), (b, c, CORAL)]:
        fig.line(x(lo), 186, x(hi), 186, colour, 3)
        for k in range(lo+1, hi):
            if k in primes:
                fig.dot(x(k), 186, 9, colour, stroke=PAPER, stroke_width=2)
                fig.label(x(k), 224, k, 19, colour, "middle", True, True)
            else:
                fig.line(x(k), 181, x(k), 191, colour)
    for k in (a, b, c):
        fig.line(x(k), 164, x(k), 198, MUTED, 2)
        fig.label(x(k), 224, k, 18, MUTED, "middle", mono=True)
    fig.line(40, 250, 960, 250)
    for i, (label, value, colour) in enumerate([
            ("Left × 2", first, BLUE), ("Right × −1", -second, CORAL), ("Total", result, INK),
            ("144 / 60", main, MUTED), ("Error", result-main, GOLD)]):
        cx = 132+184*i
        fig.label(cx, 297, label, 19, MUTED, "middle")
        fig.label(cx, 348, f"{value:+.3f}".replace("-", "−"), 27, colour, "middle", True, True)
        if i in (1, 2):
            fig.line(cx+92, 276, cx+92, 360)
    fig.save("first-intervals.svg")


def root():
    """Approximate the zero bracketed in FirstAngles.lean for the drawing only."""
    def angles(s):
        a, b = (4/5)**s, (4/3)**s
        return acos((4+a*a-b*b)/(4*a)), acos((4+b*b-a*a)/(4*b))

    def phase(s):
        alpha, beta = angles(s)
        return (14*pi-alpha)*log(4/3) - (18*pi-beta)*log(5/4)

    lo, hi = .5, 1
    assert phase(lo) > 0 > phase(hi)
    for _ in range(50):
        mid = (lo+hi)/2
        if phase(mid) > 0:
            lo = mid
        else:
            hi = mid
    s = (lo+hi)/2
    return complex(s, (14*pi-angles(s)[0])/log(5/4))


def wave():
    z = root()
    u, v = (4/5)**z, (4/3)**z
    assert abs(u+v-2) < 1e-11
    fig = Figure(475, "A wave that cancels with equal weights",
                 "For the complex power in the proof, the endpoint vectors u and v "
                 "sum to exactly 2. With double weight on u the endpoint misses 3 by about 0.289.")
    fig.label(40, 52, "Why the weight matters", 33, bold=True)
    fig.label(40, 90, "For this oscillation, the endpoints add up to twice the value at the centre.", 21, MUTED)
    fig.line(495, 128, 495, 394)

    def panel(left, mult, scale, title, subtitle):
        origin, y = left+35, 307
        def point(x):
            return round(origin+scale*x.real, 2), round(y-scale*x.imag, 2)

        def arrow(x, y, colour, label, offset):
            x1, y1 = point(x)
            x2, y2 = point(y)
            phi = atan2(y2-y1, x2-x1)
            fig.line(x1, y1, x2, y2, colour, 4)
            for sign in (-1, 1):
                fig.line(x2, y2, round(x2-11*cos(phi+.52*sign), 2),
                         round(y2-11*sin(phi+.52*sign), 2), colour, 4, stroke_linecap="round")
            fig.label((x1+x2)/2, (y1+y2)/2+offset, label, 20, colour, "middle", True)

        end = mult*u+v
        target = mult+1
        fig.label(left+226, 157, title, 23, INK, "middle", True)
        fig.line(origin-12, y, point(target)[0]+12, y, GRID, 2)
        for k in range(target+1):
            tx, ty = point(k)
            fig.line(tx, ty-6, tx, ty+6, MUTED, 2)
            fig.label(tx, ty+32, k, 17, MUTED, "middle", mono=True)
        if mult == 2:
            fig.line(*point(end), *point(target), GOLD, 3, stroke_dasharray="4 4")
        arrow(0, mult*u, BLUE, "u" if mult == 1 else "2u", -17)
        arrow(mult*u, end, CORAL, "v", -17)
        fig.dot(*point(target), 5, GOLD)
        fig.label(left+226, 382, subtitle, 20, GOLD, "middle", True)

    panel(28, 1, 190, "Equal weights", "u + v = 2 exactly")
    panel(513, 2, 125, "Double the first weight", f"2u + v misses 3 by {abs(2*u+v-3):.3f}")
    fig.label(500, 440, f"u = (4/5)ᶻ   ·   v = (4/3)ᶻ   ·   z ≈ {z.real:.6f} + {z.imag:.6f}i",
              19, MUTED, "middle")
    fig.save("first-wave.svg")


if __name__ == "__main__":
    intervals()
    wave()
