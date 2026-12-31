# Lean proofs for prime-sum walks

These proofs use the disjoint-pair turn from [Examples.lean](Examples.lean)
and the standard library in Lean 4.35.0.

With Lean available through Elan, run from the repository root.

```sh
cd lean
lake build
```

The [toolchain file](lean-toolchain) selects the version inside this
directory. The build has no external packages.

## The general period calculation

- [Halving.lean](Halving.lean) checks the [two starts at 1,301](../ELIMINATION.md).
  Theorem `same_sum_1301` verifies the selected summands and the two least
  periods of 94 and 47 turns. `same_totals` computes the same pickup totals
  at capacities one and two. Primality of the supplied pairs is checked
  in [Python](../elimination_checks.py).
- [Elimination.lean](Elimination.lean) proves that a pair of inputs 10
  is equivalent to outputs 01, and that inserting such pairs preserves
  the supply seen by subsequent visits. `scan_erase_append` proves the
  pickup recurrence under one simultaneous deletion for any binary word
  and any probe capacity. `joint_period` combines two given return
  conditions by taking the least common multiple.
- [SixExample.lean](SixExample.lean) checks every turn on all 2,510
  starts at twelve pairs with six twos. This is the largest finite
  example and the most resource-intensive part of the build.

The [global reconstruction](../STREAMS.md) and the
[general multiplicity formula](../ELIMINATION.md#counting-all-the-cycles)
are written proofs. The selected formal results above and the complete
finite examples can be checked independently of those arguments.

## Exact return times and cycle counts

- [Stride.lean](Stride.lean) proves `exact_stride` for any function.
  If a point has least period $P$, taking $n$ steps at a time gives it
  least period $P/\gcd(n,P)$ for every positive $n$.
- [Three.lean](Three.lean) proves `singleton_period` from the original
  turn function. For $n=q+3$ pairs and three twos, the word with only
  position two high first returns in $(n(n-1)-4)/\gcd(n,4)$ turns.
  The proof relates turns to queue visits, checks both paths between
  single high choices, and excludes every earlier return.
- [FiveExamples.lean](FiveExamples.lean) proves `turn_full` and
  `full_period`. For any positive length $n$ with budget $n$ a turn
  complements the word, so its first return takes two turns.
- [Counts.lean](Counts.lean) proves the three polynomial identities
  used to sum the family sizes. These are the identities after clearing
  the denominators by 6, 24 and 120. The derivation of the families,
  their individual counts and their disjointness for arbitrary $n$
  remain in the [three](../THREE-TWOS.md), [four](../FOUR-TWOS.md) and
  [five](../FIVE-TWOS.md) twos notes. The [rotation](../ROTATIONS.md)
  and [multiset](../MULTISETS.md) arguments are also written proofs.

## What stays fixed during a visit?

The [partition note](../PARTITIONS.md) reads a partition from the total
number of pickups made by a counter at each capacity.

- [Probe.lean](Probe.lean) proves the local exchange identity and
  `closed_iff` for the possible closed pickup totals. At $n\ge2b-1$,
  `closed_energy` and `unique_closed` give existence and uniqueness,
  and `energy_visit` proves that the two-scan calculation is invariant
  at every capacity and every legal word.
- [Columns.lean](Columns.lean) proves `monotone`, `concave` and
  `increments` for pickups in any binary word from an empty counter.
  This is the inequality that orders the columns at a minimum.

The arguments connecting the two scans at a minimum, reading the
largest part and realising every partition are written proofs.

## Complete finite cycle lists

Each file below checks that a turn advances every list by one place,
including the last step back to the start. The concatenated lists are
a permutation of all legal starts. Since the enumeration has no repeats,
each listed cycle has least period equal to its length.

| Twos | Pairs | Legal starts | File |
| ---: | ---: | ---: | --- |
| 3 | 7 and 8 | 64 and 93 | [ThreeExamples.lean](ThreeExamples.lean) also checks the two ring membership tests. |
| 4 | 8 | 163 | [FourExamples.lean](FourExamples.lean) checks all 13 cycles. |
| 5 | 6 and 8 | 63 and 219 | [FiveExamples.lean](FiveExamples.lean) includes the six-pair exception. |
| 5 | 10 | 638 | [TenExample.lean](TenExample.lean) proves the 24 listed periods and uses a permutation-preserving sort to check coverage. |
| 6 | 12 | 2,510 | [SixExample.lean](SixExample.lean) checks the 94 cycles by the original turn rule. |

## The [short-return note](../SHORT-RETURNS.md)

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

### Earlier examples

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
