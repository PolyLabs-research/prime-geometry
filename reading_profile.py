"""The exact minimum of a fixed target at every height, in at most two solves."""
from argparse import ArgumentParser
from dataclasses import dataclass

from reading_minimum import optimal


def stable_from(r):
    """First height from which every target with this surplus is stable."""
    if r < 0:
        raise ValueError('Surplus must be nonnegative.')
    if r <= 1:
        return r
    return r + max(1, r//2 - (6 if r % 2 else 8))


def possible_rise(H, V):
    """Return the only possible height of a rise, or None if excluded."""
    if not H or not V:
        return None
    b, d = max(H), max(V)
    # The two consecutive top repeats must form an entire run, separate
    # from smaller repeat sizes and from the sentinel zero.
    if H.count(b) != 2 or d < 3 or V.count(d) != 1 or V.count(d-1) != 1 or d-2 in V:
        return None
    step = 3*b+d-2
    return step if step > sum(H)+sum(V) else None


@dataclass(frozen=True)
class Profile:
    surplus: int
    initial: int
    change: int | None
    final: int

    def minimum(self, k):
        if k < self.surplus:
            raise ValueError('Height must be at least the surplus.')
        return self.final if self.change is not None and k >= self.change else self.initial


def profile(H, V):
    """Return the entire curve, using the proved restrictions in ReadingProfile."""
    H, V = tuple(H), tuple(V)
    if any(x <= 0 for x in H+V):
        raise ValueError('All costs must be positive.')
    r = sum(H)+sum(V)
    if H == (1,) and len(V) == 1:
        final = 1 if V[0] == 1 else 2
        return Profile(r, final+1, r+1, final)
    initial = len(optimal(r, H, V))
    step = possible_rise(H, V)
    if step is not None:
        assert step <= stable_from(r)
        final = len(optimal(step, H, V))
        if final != initial:
            assert final == initial+1
            return Profile(r, initial, step, final)
    return Profile(r, initial, None, initial)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--raises', type=int, nargs='*', default=[])
    parser.add_argument('--repeats', type=int, nargs='*', default=[])
    args = parser.parse_args()
    curve = profile(args.raises, args.repeats)
    def count(n):
        return f"{n} reading" if n == 1 else f"{n} readings"

    if curve.change is None:
        print(f'{count(curve.initial)} for every height from {curve.surplus}')
    else:
        print(f'{count(curve.initial)} for {curve.surplus} <= k < {curve.change}')
        print(f'{count(curve.final)} for k >= {curve.change}')
    print(f'All targets of this surplus have settled by height {stable_from(curve.surplus)}.')
