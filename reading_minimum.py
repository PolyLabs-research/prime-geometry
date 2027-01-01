"""Smallest identifying set from the two cost lists at a fixed height.

Only the reference tests enumerate rivals. See MINIMUM.md for the proof.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import cache

from repeat_windows import windows


def counts(a, b, w):
    """Possible numbers of raises in (a,b] of odd weight w, in steps of two."""
    if not w:
        return (0, 0)
    if w < 0 or b <= a:
        return None
    low = (w + 2*b - 2) // (2*b - 1)
    low += (w-low) % 2
    high = w // (2*a+1)
    high -= (w-high) % 2
    return (low, high) if low <= high else None


def rigid(a, b, w, n):
    """Does the total (w+n)/2 specify a unique multiset of n sizes in (a,b]?"""
    total = (w+n)//2
    return min(n, b-a-1, total-n*(a+1), n*b-total) <= 1


def _merge(up, down, n, low, high):
    """Can two different blocks exchange a step while preserving the sum?"""
    return (up and low < n) or (down and n < high)


# None is an impossible prefix. A negative suffix bound means impossible.
# A different marker rejects the path, even if no other total could fit.
_REJECT = object()


def _solve(k, H, V, required=None):
    """Return a shortest path, or check one prescribed tuple of positions."""
    T = sum(V)
    r = sum(H)+T
    if k < r or any(x <= 0 for x in (*H, *V)):
        raise ValueError("Need positive costs with total at most the height.")
    cut = k-T
    if required is None:
        # For all possible targets, every i in [r,k-r] has the same correction.
        candidates = [*range(min(k, r+1)), *range(max(r+1, k-r+1), k)]
    else:
        candidates = sorted(set(required))
        if any(i < 0 or i >= k for i in candidates):
            raise ValueError("Positions must be in [0,k).")
    positions = [-1, *candidates, k]
    h, v = Counter(H), Counter(V)
    y = {i: sum((2*a-1)*m for a, m in h.items() if a > i)
            + 2*sum(min(d, k-i)*m for d, m in v.items())
         for i in positions[1:]}
    active = {i: sum(m for a, m in h.items() if a > i) for i in candidates}

    # No edge may jump over an entire required interval. Include the middle
    # interval forced by transferring one unit from a repeat to a raise.
    barriers = [(k-hi, k-lo) for lo, hi in windows(V)]
    if V:
        barriers.append((max(H, default=0), k-max(V)))

    def successors(i, index):
        stop = min((b for a, b in barriers if i < a), default=k)
        for j in positions[index+1:]:
            if j > stop:
                break
            yield j
            if required is not None:
                break

    edges = {i: list(successors(i, index)) for index, i in enumerate(positions[:-1])}

    def advance(L, i, j):
        """Residual count range and the two exchange flags for the target."""
        if j == k:
            return None
        if i < 0:
            D = 2*r-y[j]
            B = sum(a*m for a, m in h.items() if a <= j)
            if j <= cut and j >= 2 and B >= 2:
                return _REJECT
            return (D % 2 if j else D, D, j <= cut and j > 0, j <= cut and B > 0)
        if L is None:
            return None
        w = y[i]-y[j]
        block = counts(i, j, w)
        if block is None:
            return None
        low, high = block
        lo, hi, up, down = L
        if hi < low:
            return None
        if j <= cut:
            n = active[i]-active[j]
            if not rigid(i, j, w, n) or _merge(up, down, n, low, high):
                return _REJECT
            up |= n < high
            down |= n > low
        else:
            up = down = False
        return (max((lo-high) % 2, lo-high), hi-low, up, down)

    @cache
    def dangers(i, L):
        """Bit U means a competing raise list can match through i at total U.

        At the target total T only a second raise list is dangerous.
        Repeat uniqueness for T is enforced separately by the windows.
        """
        if i < 0:
            return ((1 << (r+1))-1) ^ ((sum(H) <= 1) << T)
        if L is None:
            return 0
        lo, hi, up, down = L
        bits = 0
        for U in range(min(r, k-i, y[i]//2)+1):
            w = y[i]-2*U
            block = counts(i, k, w)
            if block is None:
                continue
            low, high = block
            if max(lo, low) > min(hi, high):  # parity is y[i] on both sides
                continue
            if U == T:
                n = active[i]
                if rigid(i, k, w, n) and not _merge(up, down, n, low, high):
                    continue
            bits |= 1 << U
        return bits

    def prepend(i, j, R):
        """Largest possible last column after the segment from cap k-j to k-i."""
        if i < 0 or R < 0 or y[i] % 2:
            return -1
        mass = (y[i]-y[j])//2
        return mass//(j-i) if mass <= R*(j-i) else -1

    @cache
    def possible(j, R):
        """Bit U means some repeat list of total U can match from j onwards."""
        if j == k:
            return (1 << (r+1))-1
        if R < 0:
            return 0
        cap = k-j
        mass = y[j]//2
        return sum(1 << U for U in range(max(cap+1, mass), r+1)
                   if U-mass <= (U-cap)*R)

    # Generate the suffix bounds that can occur, then join them to prefixes
    # with the reverse transition. The state at k has no previous segment.
    suffix = {k: {r}}
    for i in reversed(candidates):
        suffix[i] = {prepend(i, j, R) for j in edges[i] for R in suffix[j]}

    best = {i: defaultdict(dict) for i in positions}
    best[-1][-1][None] = ()
    for i in positions[:-1]:
        for j in edges[i]:
            for R in suffix[j]:
                prev = prepend(i, j, R)
                for L, path in best[i].get(prev, {}).items():
                    if dangers(i, L) & possible(j, R):
                        continue
                    new = advance(L, i, j)
                    if new is _REJECT:
                        continue
                    nxt = path+(j,) if j < k else path
                    bucket = best[j][R]
                    old = bucket.get(new)
                    if old is None or (len(nxt), nxt) < (len(old), old):
                        bucket[new] = nxt
        best[i].clear()
    return best[k][r].get(None)


def optimal(k, H, V):
    """Lexicographically first smallest set of identifying positions."""
    result = _solve(k, H, V)
    assert result is not None
    return result


def identifies(k, H, V, positions):
    """Test any proposed set, ignoring order and duplicate readings."""
    return _solve(k, H, V, positions) is not None


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('height', type=int)
    parser.add_argument('--raises', type=int, nargs='*', default=[])
    parser.add_argument('--repeats', type=int, nargs='*', default=[])
    args = parser.parse_args()
    result = optimal(args.height, args.raises, args.repeats)
    print(f'Minimum {len(result)} at positions {result}')
