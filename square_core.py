"""Where square offsets survive for b = k(k+1)/2 + r. See CORE.md."""

from growth import exponent
from periods import triangular
from quasi import Family


def shared(k, r, margin=0):
    """Positions aligned to the natural centre in every top-degree family."""
    if not 0 <= r <= k or margin < 0:
        raise ValueError("Expected 0 <= r <= k and a nonnegative margin")
    return range(r+margin, k-r-margin+1)


def by_centre(k, r, vertical, margin=0):
    """Restrict to a given total cost of repeated sizes."""
    if not 0 <= vertical <= r <= k or margin < 0:
        raise ValueError("Invalid row, centre or margin")
    return range(r-vertical+margin, k-vertical-margin+1)


def guarantee(k, r):
    """Minimum, over candidates, of the longest shifted square run."""
    if not 0 <= r <= k:
        raise ValueError("Expected 0 <= r <= k")
    return max(k+1-r, (2*k+3-r+3)//4)


def build(k, horizontal, vertical):
    """Add one to the first p distinct sizes per horizontal cost p."""
    if k < 1 or min((*horizontal, *vertical), default=0) < 0 or sum(horizontal)+sum(vertical) > k:
        raise ValueError("Costs must be nonnegative and total at most the positive height")
    sizes = [k-i+sum(p > i for p in horizontal) for i in range(k)]
    return Family.build(sorted(sizes+[d for d in vertical if d], reverse=True))


def extremal(k, r):
    """Construct a candidate whose longest square run is as short as possible."""
    length = guarantee(k, r)
    remaining = k+1-length
    d = min(remaining, length-1)
    a = remaining-d
    t = max(0, a-length)
    return build(k, [a, t], [d]+[1]*(r-a-t-d))


def longest_run(offsets):
    """Read the actual gaps. Return the earliest longest run as a range."""
    if not offsets:
        return range(0)
    best = range(1)
    start = 0
    last = None
    for j, (left, right) in enumerate(zip(offsets, offsets[1:]), 1):
        gap = left-right
        if gap <= 0:
            raise ValueError("Expected strictly decreasing offsets")
        if gap % 2 == 0:
            start = j
        elif last is None or gap != last+2:
            start = j-1
        if j+1-start > len(best):
            best = range(start, j+1)
        last = gap
    return best


def describe(b):
    if b < 1:
        raise ValueError("Use a positive budget")
    k = exponent(b)
    base = triangular(k)
    r = b-base
    indices = shared(k, r)
    print(f"Budget {b} = {base} + {r}   height {k}")
    print("  Shared indices", list(indices))
    print("  First budget with none", base+k//2+1)
    print("  Positions shared within each centre", k-r+1)
    print("  Sharp guarantee for a local square run", guarantee(k, r))


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("budgets", nargs="+", type=int)
    args = parser.parse_args()
    for b in args.budgets:
        if b < 1:
            parser.error("Budgets must be positive")
        describe(b)
