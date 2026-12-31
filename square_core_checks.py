"""Check square geometry directly on partitions and sum-of-minima offsets."""

from collections import defaultdict
from csv import DictReader
from pathlib import Path

from growth import exponent
from periods import contenders, triangular
from square_core import build, by_centre, extremal, guarantee, longest_run, shared


def costs(f):
    sizes = sorted(set(f.parts), reverse=True)
    k = len(sizes)
    horizontal = [i+1 for i, g in enumerate(f.gaps) for _ in range(g-1)]
    vertical = [x for x in sizes for _ in range(f.parts.count(x)-1)]
    return k, horizontal, vertical


def check(k, r):
    fs = contenders(triangular(k)+r)
    all_indices = set(range(k+1))
    centres = defaultdict(lambda: set(range(k+1)))
    lengths = []
    for f in fs:
        height, h, v = costs(f)
        assert height == k and sum(h)+sum(v) == r
        assert build(k, h, v) == f
        centre = k*k+2*sum(v)
        aligned = set()
        for i, x in enumerate(f.offsets):
            up = sum(2*p-1 for p in h if p > i)
            down = sum(2*max(0, i+d-k) for d in v)
            assert not (up and down)
            assert x+i*i == centre+up-down
            if x+i*i == centre:
                aligned.add(i)
        assert aligned == set(range(max(h, default=0), k-max(v, default=0)+1))
        all_indices &= aligned
        centres[sum(v)] &= aligned
        run = longest_run(f.offsets)
        lengths.append(len(run))
        # Recover the centre of the shifted run directly from the first gap.
        if len(run) >= 2:
            i = run.start
            t = (f.offsets[i]-f.offsets[i+1]-1)//2
            assert t >= i
            assert len({f.offsets[j]+(t+j-i)**2 for j in run}) == 1
    assert all_indices == set(shared(k, r))
    assert bool(all_indices) == (2*r <= k)
    assert set(centres) == set(range(r+1))
    for v, indices in centres.items():
        assert indices == set(by_centre(k, r, v))
        for w, other in centres.items():
            assert len(indices & other) == max(0, k-r+1-abs(w-v))
    assert min(lengths) == guarantee(k, r)
    witness = extremal(k, r)
    assert witness in fs and len(longest_run(witness.offsets)) == min(lengths)
    # The universal endpoints are sharp even using just the two extreme centres.
    if r:
        assert set.intersection(centres[0], centres[r]) == all_indices
    return len(fs)


def compare_periods():
    """Cross-tabulate the existing period survey against the new cutoff."""
    groups = defaultdict(list)
    budgets = []
    for name in ("losses.csv", "losses-extension.csv"):
        with Path(__file__).with_name(name).open(newline="") as stream:
            for row in DictReader(stream):
                b = int(row["budget"])
                budgets.append(b)
                k = exponent(b)
                common = bool(shared(k, b-triangular(k)))
                full = int(row["period"]) == int(row["joint"])
                groups[common, full].append(b)
    assert budgets == list(range(1, 121))
    assert len(groups[True, True]) == 64 and not groups[True, False]
    assert len(groups[False, True]) == 53 and groups[False, False] == [9, 26, 27]
    print("Of 56 surveyed budgets with no shared position, 53 retain the full period.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without optimisation to enable checks.")
    total = sum(check(k, r) for k in range(1, 16) for r in range(k+1))
    print(f"Verified {total:,} leading partitions across all 135 positive budgets through height 15.")
    for k in [16, 29, 50, 101, 200]:
        for r in range(k+1):
            f = extremal(k, r)
            assert sum(f.parts) == triangular(k)+r
            assert len(longest_run(f.offsets)) == guarantee(k, r)
    print("Extremal constructions also checked at heights 16, 29, 50, 101 and 200.")
    compare_periods()
