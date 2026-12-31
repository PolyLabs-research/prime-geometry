# Lean checks for short returns

The [working note](../SHORT-RETURNS.md) proves a period bound and counts
cycles for the disjoint pairs. The files here check parts of that proof
and the examples. They use the standard library in Lean 4.35.0.

With Lean available through Elan, run from the repository root.

```sh
cd lean
lake build
```

The [toolchain file](lean-toolchain) selects the version inside this
directory. The build has no external packages.

## What is checked?

- [Switch.lean](Switch.lean) proves `switch_any_upper` for arbitrary
  $m\ge1$. In $2m+1$ positions, the alternating word beginning with 1
  has exact period two at budget $m+1$. Change any one of its upper
  choices to 0 and reduce the budget to $m$. The least period becomes
  $2m+2$. The proof uses the same turn function as the finite examples.
  Positions are numbered from zero, so the switched index is even.
  Theorem `same_sum_161` verifies both lists of selected summands, the
  budgets, the total and the two least periods in the worked example.
- [Examples.lean](Examples.lean) defines a visit and a turn on a list of
  bits in reading order. It proves that legal starts stay legal and the
  enumeration lists each exactly once. Theorems `turn_isolated` and
  `turn_adjacent` prove the update of a whole window of arbitrary length
  under the respective local bit and weight conditions. The first hidden
  place in the proof has index $i$, so the visible window starts at
  $i+1$ or $i+2$. After one turn it starts at $i$.
- [Transfer.lean](Transfer.lean) models rows of a returning orbit with a
  successor permutation having no cycles of length one or two. Given the
  visit and supply equations, `single_iff_edge`, `step` and `propagates`
  show why a column with a single 1 forces the unit transfer and another
  such column. These statements apply to any number of successive columns.
- [Arithmetic.lean](Arithmetic.lean) proves that column counts in the range
  $kb<2(n+1)$ include a 1, given the supply bound and balance equation.
  Under the counting equation it proves that closing the circuit is
  equivalent to divisibility, determines the candidate period and checks
  the converse arithmetic.

## Finite examples

`cycle_lengths_161` checks that each of the [three displayed
cycles](../figures/three-cycles.svg) follows the actual turn rule,
including its closing step, and that together they cover exactly the
16 starts without repetition. `returns_163` checks the two alternating
starts and rules out three-turn returns. `first_return_7_3` proves that
no legal word returns in one through seven turns and that `0101000`
returns in eight.

The arguments relating a whole orbit to the cyclic array, counting all
ring placements and proving the general boundary classification remain
in the written proof. These files do not yet form an end-to-end Lean
proof of the classification.
