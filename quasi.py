"""Exact eventual first returns in the disjoint-pair walk. See QUASI.md.

Polynomials use ascending integer coefficients. The practical divisor bound
and the cutoff checks in this program are separate from the Lean proof.
"""

from collections import Counter
from dataclasses import dataclass
from math import comb, gcd, lcm

from growth import candidates, exponent
from partitions import partitions


def evaluate(coeffs, n):
    value = 0
    for a in reversed(coeffs):
        value = n*value + a
    return value


def _multiply(coeffs, offset):
    """Multiply by n - offset."""
    return tuple(x - offset*y for x, y in zip((0,) + coeffs, coeffs + (0,)))


@dataclass(frozen=True)
class Family:
    parts: tuple
    offsets: tuple
    gaps: tuple
    numerator: tuple

    @classmethod
    def build(cls, parts):
        """Combine consecutive columns of equal height into one step."""
        parts = tuple(parts)
        if not parts or min(parts) < 1 or tuple(sorted(parts, reverse=True)) != parts:
            raise ValueError("Expected a nonempty decreasing partition")
        sizes = tuple(sorted(set(parts), reverse=True)) + (0,)
        offsets = tuple(2*sum(min(x, t) for x in parts) - t for t in sizes)
        gaps = tuple(a-b for a, b in zip(sizes, sizes[1:]))
        f, product = (1,), (1,)
        for i, q in enumerate(gaps):
            f = tuple(x + q*y for x, y in
                      zip(_multiply(f, offsets[i+1]), product + (0,)))
            product = _multiply(product, offsets[i])
        return cls(parts, offsets, gaps, f)

    def divisor(self, n):
        """Integer polynomial gcd, valid even at a formal offset n = c_i."""
        f, product, d = 1, 1, 1
        for i, q in enumerate(self.gaps):
            h = n - self.offsets[i]
            d = gcd(d*h, f)
            f = (n - self.offsets[i+1])*f + q*product
            product *= h
        return gcd(d*n, f)

    def modulus(self):
        """Least common multiple of all divisor values, a valid period."""
        return lcm(*(self.divisor(c) for c in self.offsets))

    def period(self, n):
        if n <= self.offsets[0]:
            raise ValueError("The partition does not fit this width")
        t, rem = divmod(evaluate(self.numerator, n), self.divisor(n))
        if rem:
            raise ArithmeticError("Nonintegral return time")
        return t


def shortest(word):
    """Reduce a complete period to its shortest repeating block."""
    for size in range(1, len(word)+1):
        if len(word) % size == 0 and all(v == word[i % size] for i, v in enumerate(word)):
            return word[:size]
    raise ValueError("Empty period")


def positive_from(coeffs):
    """A cutoff beyond which an integer polynomial is strictly positive."""
    cs = list(coeffs)
    while cs and cs[-1] == 0:
        cs.pop()
    if not cs or cs[-1] < 0:
        raise ValueError("Need a positive leading coefficient")

    def certificate(n):
        # Coefficients of the polynomial in n + x.
        return evaluate(cs, n) > 0 and all(
            sum(c*comb(i, j)*n**(i-j) for i, c in enumerate(cs) if i >= j) >= 0
            for j in range(1, len(cs)))

    lo, hi = -1, 1
    while not certificate(hi):
        hi *= 2
    while hi > lo + 1:
        mid = (lo+hi)//2
        if certificate(mid):
            hi = mid
        else:
            lo = mid
    return hi


@dataclass
class Law:
    budget: int
    families: list
    branches: list
    cutoff: int
    exceptions: list

    def value(self, n):
        """Evaluate the eventual formula. Earlier widths can be exceptions."""
        i, d = self.branches[n % len(self.branches)]
        raw = evaluate(self.families[i].numerator, n)
        value, rem = divmod(raw, d)
        if rem:
            raise ArithmeticError("Nonintegral branch")
        return value


def analyse(b, limit=1_000_000):
    """Enumerate complete divisor periods, then certify eventual dominance.

    The limit is a memory guard on explicit residue tables. For a single
    width of any budget use growth.longest, which needs no residue table.
    """
    if b < 1:
        raise ValueError("Use positive budgets. The zero-budget walk is fixed.")
    k = exponent(b)
    families = [Family.build(p) for p in partitions(b, b) if len(set(p)) == k]
    families.sort(key=lambda f: f.numerator[::-1], reverse=True)
    if len(set(f.numerator for f in families)) != len(families):
        raise ValueError("Repeated numerators require grouping possible ties")
    blocks = []
    for f in families:
        m = f.modulus()
        if m > limit:
            raise ValueError(f"Divisor table of {m:,} exceeds limit of {limit:,}")
        blocks.append(shortest([f.divisor(n) for n in range(m)]))
    m = lcm(*map(len, blocks))
    if m > limit:
        raise ValueError(f"Joint table of {m:,} exceeds limit of {limit:,}")
    # All leading coefficients are one. At equal divisor take the
    # lexicographically larger numerator, i.e. the smaller index.
    branches = []
    for n in range(m):
        d, i = min((block[n % len(block)], j) for j, block in enumerate(blocks))
        branches.append((i, d))
    branches = shortest(branches)

    top_cutoff = 2*b
    cutoff = 4*b
    for i, d in set(branches):
        p = families[i].numerator
        for j, other in enumerate(families):
            if i == j:
                continue
            # A higher-ranked rival can only lose with a strictly larger divisor.
            e = d + int(j < i)
            delta = [e*x - d*y for x, y in zip(p, other.numerator)]
            top_cutoff = max(top_cutoff, positive_from(delta))
        if k >= 2:
            # All lower-degree periods are at most (n+b)*n^(k-2) for n >= 4*b.
            delta = list(p)
            delta[k-1] -= d
            delta[k-2] -= d*b
            cutoff = max(cutoff, positive_from(delta))
    cutoff = max(cutoff, top_cutoff)
    law = Law(b, families, branches, cutoff, [])
    for n in range(2*b, cutoff):
        forecast = law.value(n)
        if n >= max(top_cutoff, 4*b) and (k == 1 or forecast > (n+b)*n**(k-2)):
            continue
        best = max(t for _, t in candidates(n, b))
        if forecast != best:
            law.exceptions.append((n, forecast, best))
    return law


if __name__ == "__main__":
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("b", type=int, help="positive budget of twos")
    parser.add_argument("--width", type=int, help="evaluate the eventual formula at this width")
    parser.add_argument("--limit", type=int, default=1_000_000, help="maximum residue table length")
    args = parser.parse_args()
    law = analyse(args.b, args.limit)
    print(f"Budget {law.budget}, degree {exponent(law.budget)}")
    print("Combined period", len(law.branches))
    choices = [i for i, _ in law.branches]
    print("Winning partition period", len(shortest(choices)))
    print("Distinct polynomial curves", len(set(law.branches)))
    for i, count in sorted(Counter(choices).items()):
        f = law.families[i]
        print(f"{f.parts} wins {count:,} residues. Numerator coefficients, constant first {f.numerator}")
    print("Dominance certified from", law.cutoff)
    print("Last exception at or above twice the budget (width, prediction, maximum)",
          law.exceptions[-1] if law.exceptions else "none")
    if args.width is not None:
        if args.width < 2*args.b:
            parser.error("For smaller widths use growth.py")
        i, d = law.branches[args.width % len(law.branches)]
        print(f"Eventual formula at {args.width:,} pairs uses {law.families[i].parts} and divisor {d}")
        print(f"Formula gives {law.value(args.width):,} turns")
        print(f"Actual maximum {max(t for _, t in candidates(args.width, args.b)):,} turns")
