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

[Staircase.lean](Staircase.lean) defines the same square-difference LCM
used in [PeriodCheck.lean](PeriodCheck.lean) and the new
[analytic proof package](../analytic/README.md). The latter builds
separately with Mathlib and proves the equivalence with RH.

## The general counting theorem

Fix a number of pairs $n>0$, a budget $b$ and a first-return time $T>0$.
How many different cycles take exactly $T$ turns? The function
[`spectrum n b T`](Spectrum.lean) computes this number using integer
arithmetic on partitions and spacing periods. The theorem
**`PrimeGeometry.Layers.general_counting`** proves that its answer counts
the cycles of the [original turn rule](Examples.lean) exactly once.

More precisely, there exists a list of distinct representatives of length
`spectrum n b T`. Each is legal and returns exactly at multiples of $T$.
Every legal word of that least period occurs on a cycle in the list.
Two representatives on the same cycle must be equal. The companion
`spectrum_size` counts the individual words by multiplying by $T$.

To inspect the statement, its axioms and two calculations, run the
following from the `lean` directory after `lake build`.

```sh
lake env lean --stdin <<'LEAN'
import Spectrum
open PrimeGeometry.Layers
#check general_counting
#print axioms general_counting
#eval spectrum 13 6 47
#eval spectrum 13 6 94
LEAN
```

The two results are **2** and **8**. The kernel reports only Lean's
standard `propext`, `Classical.choice` and `Quot.sound`. For a replay of
the proof and all its imports in a fresh environment, run
`lake env leanchecker --fresh Spectrum`.

### How to follow the proof

1. **Where can we cut a cycle?** [QueueWalk.lean](QueueWalk.lean) stores
   the word and the free supply. At a blocked zero, append a zero and
   remove every 10 at once. [Decode.lean](Decode.lean) and
   [Reduction.lean](Reduction.lean) prove unique reconstruction from a
   shorter queue and one extra count per gap. The zero-budget case has
   a single state.
2. **How long does a shorter visit take?** [Expansion.lean](Expansion.lean)
   cuts at a surviving bit. If the short visit emits 0, remove a final
   zero from the woven word. If it emits 1, add a final one. Theorem
   `splice` checks the resulting queue update at every cut.
   [Lift.lean](Lift.lean) proves that the inserted pairs contain no
   block. Moving to a block therefore identifies both the shorter phase
   and the gap pattern on any alleged early return.
3. **How many choices are different cycles?** [Patterns.lean](Patterns.lean)
   proves the binomial and divisor recurrence for $N_d$, the number of
   indexed patterns of least period $d$. If the shorter visit period is
   $L$, there are $L N_d$ choices. [OrbitCount.lean](OrbitCount.lean)
   groups them by simultaneous rotation into classes of size
   $P=\operatorname{lcm}(L,d)$. Theorem `same_cycle` in
   [Lift.lean](Lift.lean) proves these classes are exactly the expanded
   cycles. [Totals.lean](Totals.lean) counts their inserted pairs $I$.
   [Counting.lean](Counting.lean) proves the update to $P+2I$ visits
   and $L N_d/P$ cycles per shorter cycle.
4. **Which families occur?** A [label](Families.lean) lists
   $(H_i,d_i)$ from the outermost column inwards. Theorems
   `visit_multiplicity` and `realized_partition` in
   [Spectrum.lean](Spectrum.lean) give the exact blocked visit cycles
   per label and the condition $n+a>2b$ on the largest part $a$.
   [Coverage.lean](Coverage.lean) and [Unique.lean](Unique.lean) show that
   every blocked start has one label. [Labels.lean](Labels.lean)
   enumerates the valid labels, including ones that contribute zero.
5. **How do we count turns?** [TurnCount.lean](TurnCount.lean) splits
   a visit cycle of length $L$ into $\gcd(n,L)$ turn cycles.
   [Unblocked.lean](Unblocked.lean) proves that the remaining starts
   come in complementary pairs. [Spectrum.lean](Spectrum.lean) adds
   all contributions with the requested first-return time, including
   contributions from different partitions.

The formal result covers the binary disjoint-pair model. Lean uses
finite queues to establish the counting argument in [STREAMS.md](../STREAMS.md).
The [Python calculator](../elimination.py) uses a separate, faster
implementation. Its code and its finer unblocked **visit** counts
remain outside the formal proof. The interpretation of the largest
part as the maximum free
supply is a separate written argument.

## The longest first return

Read [the growth note](../GROWTH.md) for the argument. The Lean
entry point is [GrowthCheck.lean](GrowthCheck.lean). The proofs
use the same legal words and turn function as `general_counting`.

- [Growth.lean](Growth.lean) proves `longest_growth`. For a fixed
  budget $b$, choose the integer $k$ with $k(k+1) \le 2b < (k+1)(k+2)$.
  At every $n>0$ with $n\ge4b$, an attained maximum $T$ satisfies
  $n^k\le C(b,k)T$ and $nT\le(n+b)n^k$. The quantity `loss b k` gives
  the explicit constant $C(b,k)$. The theorem `family_growth` bounds
  every realized label by its own degree.
- [GrowthDegree.lean](GrowthDegree.lean) identifies the degree with
  the number of distinct part sizes. [GrowthUpper.lean](GrowthUpper.lean)
  gives the triangular bound. [GrowthWitness.lean](GrowthWitness.lean)
  constructs a partition attaining it.
- [GrowthBlocks.lean](GrowthBlocks.lean) interprets `scale` as the
  number of blocked visits. [GrowthScale.lean](GrowthScale.lean) proves
  its conservation identity and divisibility laws.
  [GrowthSharp.lean](GrowthSharp.lean) gives the uniform upper bound.
- [GrowthFull.lean](GrowthFull.lean) proves `full_max`. One pattern
  per partition realizes a turn period divisible by every other period
  for that partition. The function `fullQueue` constructs a starting word.
- [SixSmall.lean](SixSmall.lean) handles widths 6 to 9.
  [SixMaximum.lean](SixMaximum.lean) proves the exact maximum for
  **every** $n\ge10$. It uses two [closed forms](GrowthSix.lean),
  [forced spacings](GrowthStair.lean) and a [bound on the other nine
  partitions](SixOthers.lean). The theorem `cubic_from_73` establishes
  the final change of winner. The integer results on residues give
  the limit statements in the note by elementary real arithmetic.
- [Billion.lean](Billion.lean) compares all 385 partitions at 100 pairs
  and 18 twos. Theorems `billion_longest` and `billion_multiplicity`
  certify the maximum of **1,190,030,047 turns** and the **four cycles**
  that reach it. [BillionWord.lean](BillionWord.lean) proves membership
  and exact first return for the published word.

Check the statements after building, then replay the imported declarations.

```sh
lake env lean --stdin <<'LEAN'
import GrowthCheck
open PrimeGeometry.Layers
#check longest_growth
#check six_longest
#check billion_word
#print axioms longest_growth
#print axioms billion_longest
#print axioms billion_multiplicity
LEAN
lake env leanchecker --fresh GrowthCheck
```

## A repeating choice of polynomial

[Quasi.lean](Quasi.lean) proves `longest_quasipolynomial` for every
budget. A fixed shift of the width keeps the polynomial coefficients
natural. After one common threshold each remainder class uses a fixed
polynomial divided by a positive constant. The stronger theorem
`stable_winners` also fixes which other partitions tie the winner.
Read the [illustrated argument](../QUASI.md).

- [QuasiFactor.lean](QuasiFactor.lean) expresses the exact divisor
  relating the raw recurrence to a partition's full spacing period.
  [QuasiCongruence.lean](QuasiCongruence.lean) and
  [QuasiPeriod.lean](QuasiPeriod.lean) give a periodic divisor at
  every width above twice the budget.
- [QuasiPolynomial.lean](QuasiPolynomial.lean) defines `NatPoly` and
  proves eventual comparison by writing polynomials in Horner form.
  [QuasiCurves.lean](QuasiCurves.lean) gives the polynomial for a fixed
  partition and [QuasiWinner.lean](QuasiWinner.lean) handles all ties.
- [Seven.lean](Seven.lean) proves the winning partition is unique
  from 21 pairs at budget seven. [SevenForms.lean](SevenForms.lean)
  gives both cubics and [SevenCompare.lean](SevenCompare.lean) proves
  the smaller divisor selects the winner. [SevenOthers.lean](SevenOthers.lean)
  bounds all other partitions and verifies the last exception at 20.
- [SevenDivisors.lean](SevenDivisors.lean) proves the 1,100-width
  period for the winning choice and the 2,200-width period for the
  choice and divisor together. Each divides every eventual period
  for the corresponding data. There are 14 distinct pairs.

After `lake build`, run the following from this directory.

```sh
lake env lean --stdin <<'LEAN'
import QuasiCheck
open PrimeGeometry.Layers
#check longest_quasipolynomial
#check stable_winners
#check seven_longest
#check seven_frequencies
#print axioms longest_quasipolynomial
#print axioms seven_longest
#print axioms seven_branch_least
LEAN
lake env leanchecker --fresh QuasiCheck
```

The sharper period bounds, triangular divisor formula, limit and
computations at eight and fifteen twos in the note are separate
written and computational results.

## Shortest formula periods

[LeastPeriod.lean](LeastPeriod.lean) proves that a known period is
minimal if removing any single prime factor gives a failed shift.
The result applies to every periodic sequence, including eventual
shifts that only start repeating later.

[PeriodCheck.lean](PeriodCheck.lean) defines the lcm of nonadjacent
square differences. Its theorem `predicted_periods` proves that
the predictions at six and ten twos, 72 and 720, are the shortest
eventual divisor periods. The [general staircase proof](../PERIODS.md)
and the search for arbitrary budgets are separate written and Python
results.

- [TenDefs.lean](TenDefs.lean) and [TenForms.lean](TenForms.lean)
  give the quartic numerator and the gcd of four products for the
  staircase. [TenPeriod.lean](TenPeriod.lean) proves periodicity
  and minimality for the six- and ten-twos divisors.
- [TenWinner.lean](TenWinner.lean) proves the last exception at 1,440
  and strict dominance from 1,441 onwards. The theorem `ten_quartic`
  in [PeriodCheck.lean](PeriodCheck.lean) gives the exact maximum
  for the original walk. The theorem `ten_curves` counts the 36
  distinct divisors in a complete period.

From this directory, run

~~~sh
lake build
lake env leanchecker --fresh PeriodCheck
~~~

## Which changes affect the winning formula?

[Visibility.lean](Visibility.lean) ranks distinct numerator polynomials
in coefficient order. The theorem **changed_iff** gives an exact test
for a change of label, including ties. **hidden_iff** applies it to
a whole shift. **no_loss** proves that a visible change at every
prime shift suffices for the full combined period to be minimal.
**ratio_forces_change** verifies the two-candidate inequality used in
the [one-extra-two proof](../LOSSES.md#one-above-a-triangular-budget).

The bounds for that infinite family and the survey of 105 budgets
are written and computational results. After building, replay the
formal comparison proofs with the following command.

~~~sh
lake env leanchecker --fresh Visibility
~~~

## When the smallest divisor needs the entire period

[Exposure.lean](Exposure.lean) proves **minimum_full_period**.
If each prime shift changes some candidate's divisor while that
candidate wins on both sides, then the minimum alone retains the
full period. Repeated numerator polynomials are allowed. This is
the final step of [the growing interval argument](../BAND.md).
The asymptotic construction of those witnesses is a written proof.

~~~sh
lake build
lake env leanchecker --fresh Exposure
~~~

## Where the shared square positions disappear

The [square geometry note](../CORE.md) describes a partition by the
costs of raising initial segments and repeating sizes. In the namespace
`PrimeGeometry.Squares`, [SquareCore.lean](SquareCore.lean) proves
`shared_iff`, `shared_run`, `centre_iff` and `pair_overlap`.
[SquareRun.lean](SquareRun.lean) proves the lower bound on the
longest shifted run and constructs a candidate attaining it.

[SquareOffsets.lean](SquareOffsets.lean) derives the offsets from the
rows built from those costs. Its theorem `longest_guarantee` gives
both bounds for actual square runs of offsets. The inverse mapping
from leading partitions to costs is explained in the note and tested
in [Python](../square_core_checks.py). Replay all three modules with
`lake env leanchecker --fresh SquareOffsets` after building.

## Can overlapping groups hide a change?

[Overlap.lean](Overlap.lean) proves `meets_every_26` for the cost lists
and `one_change_iff` for a shift under which only one candidate's divisor
can change. [OverlapBounds.lean](OverlapBounds.lean) proves upper bounds
on the best possible rival ratios in two reduced tables using kernel
evaluation. The theorem `hidden_of_covered` explains how such a table
proves a shift invisible when it covers the cheaper endpoints.

The [finite checks](../overlap_checks.py) rebuild the local periods and
verify the tables against the partitions in the [overlap note](../OVERLAP.md).
Replay with `lake env leanchecker --fresh OverlapBounds` after building.

## Two shared positions

[TwoPositions.lean](TwoPositions.lean) gives the exact overlap condition
`two_positions` and the comparison lemmas `short_block`,
`half_gain_products` and `positional_cost` used in the
[written argument](../RANGE.md). It imports the earlier
`minimum_full_period` theorem. Replay with
`lake env leanchecker --fresh TwoPositions` after building.

The estimates and the simultaneous choice of widths are in the
written argument. The two-position conjecture remains open.

## Displaced square stretches

[Displaced.lean](Displaced.lean) assigns a boundary vertex to the
new stretch. In `PrimeGeometry.Squares`, `centre_formula` and
`centre_band` locate its centre between two consecutive squares.
Theorems `centre_shift` and `same_index` recover first the shift and
then the index when the corresponding data agree. Theorems
`first_shift_iff`, `shifted_suffix`, `prefix_distance` and
`shifted_middle` describe the case with one active repeat.

[DisplacedExample.lean](DisplacedExample.lean) uses kernel evaluation
of the gcd products. Theorems `Nineteen.shifted_five` and
`Nineteen.changing_minimum` check the five square positions and two
strict minima over the twenty listed choices. Replay both modules
with `lake env leanchecker --fresh DisplacedExample` after building.

The [written proof](../DISPLACED.md) covers reconstruction from
centre counts, simultaneous width choices and the resulting period
bound. The [finite survey](../displaced_survey.py) verifies the
local periods and the prime powers supplied by the different runs.
These parts have no Lean proof here.

## The half-length rule

[HalfLength.lean](HalfLength.lean) works in `PrimeGeometry.Squares`.
For heights at least 128, `half_triple` builds a long arc and
three offsets congruent modulo a chosen odd number strictly above
the height and at most twice the height plus one. The theorem
`prescribed_distance` gives the arithmetic parameters for a raise
producing a chosen distance near a square. The lemmas
`excess_identity` and `triple_needs_step` check the arithmetic
behind the local comparison. The theorem `SixtyFour.two_widths`
evaluates the offset list and both full gcd products from the
[diagram](../figures/half.svg) in the kernel.

Replay with `lake env leanchecker --fresh HalfLength`. The
[written argument](../HALF.md) covers the period deductions, the
balance of costs and the remaining prime ranges. The 702-budget
survey and the finite cases through height 127 use the
[separate verifier](../half_checks.py). The [follow-up](../CUTOFF.md)
gives two counterexamples to the general rule.

## Where the half-length rule fails

[FirstCutoff.lean](FirstCutoff.lean) verifies the numerical exclusions
at 44,404, the two budget and offset calculations, the valuations
and the square run bounds. [Cutoff.lean](Cutoff.lean) works at 293,445.
For arbitrary positive cost lists, `score_bound` limits every triple
score to 12 and every arc at equality to 382 positions.
`classify` and `all_hits` give the 70 possible cost lists and
`positions` and `boundary` check the change at the cutoff.
[SquareRun.lean](SquareRun.lean) supplies the two breaks in a
single-raise, single-repeat list.

Replay with `lake env leanchecker --fresh FirstCutoff` and
`lake env leanchecker --fresh Cutoff`. The [written argument](../CUTOFF.md)
deduces the period losses. The first-loss claim also uses the
[finite search](../cutoff_search.py), outside Lean.

## Keeping marked positions and steps

[Sparse.lean](Sparse.lean) works in `PrimeGeometry.Squares.Sparse`.
`balance` preserves the sum and count of a bin using two consecutive
values. `Match` records the information retained across a cut.
`keep_point` preserves an interior offset and both incident repeat
counts. `keep_pair` preserves two consecutive offsets and their
size gap. The comparison lemmas `occupied`, `empty_single` and
`empty_pair` verify the arithmetic after expressing the valuations
in terms of the hit counts and savings. `guard` and `unique_in_band`
handle gaps and short intervals.

Run `lake env leanchecker --fresh Sparse` after building.
The [written proof](../SPARSE.md) gives the choice of marks, the
period deductions and the global bound of 15 cost types. These
parts have yet to be formalized.

## Why three types fail

[ThreeTypes.lean](ThreeTypes.lean) works in
`PrimeGeometry.Squares.ThreeTypes`. For every list at height 76
with surplus 67 through 76, `force_four` bounds the score at
three by twelve. Equality forces positions 61, 75 and 76,
46 repeats costing exactly 66, and at least four types.
The hypotheses take divisibility witnesses for the two distances
and the unit tests when the gap and point penalties vanish.
`witnesses` checks the two explicit geometries at 2,993.

Run `lake env leanchecker --fresh ThreeTypes` after building.
The [first-loss calculation](../TYPES.md), including the search
at earlier budgets, and the [universal upper bound](../FOUR.md)
use additional arguments outside Lean.

## How many types can win?

[FiveTypes.lean](FiveTypes.lean) enumerates pairs of decreasing
lists using `GrowthPartitions`. Theorem `mem_choices` checks
coverage. Theorems `below` and `census` check the first surplus
admitting five types and the two such lists among 300 choices.
Theorems `first_minimum` and `second_minimum` compute the omission
product gcds at widths 149 and 256. They establish strict minima
of 12 and 32, rising to 16 and 48 under the four-type restriction.

[TypeBudget.lean](TypeBudget.lean) proves `attainable` for
arbitrary positive cost lists. The exact minimum budget for
$t>0$ types is $\lfloor(t+1)^2/4\rfloor$ in surplus units.
Theorem `necessary` assumes each candidate can beat every candidate
of smaller type count at some width. It shows that a cap preserving
the minimum at every width must allow every affordable count.

Run `lake env leanchecker --fresh FiveTypes` and
`lake env leanchecker --fresh TypeBudget` after building.
The [written argument](../WINNERS.md) relates these checks to
actual first returns. The full table of 300 winning widths and
the asymptotic strict comparisons are outside these modules.

## Comparing several square centres

[CentrePrice.lean](CentrePrice.lean) proves `price` for every positive
number of marked repeats and every natural shift. Theorem
`total_price` sums the identity over a list of shifts. Theorem
`second_difference` recovers the count at each positive shift
from the total excess above three consecutive levels.

Run `lake env leanchecker --fresh CentrePrice` after building.
The [written proof](../CENTRES.md) uses these identities, the
canonical centres from [Displaced.lean](Displaced.lean) and
additional estimates outside Lean. The [winning progressions](../ALL-WINNERS.md)
are checked separately in Python.

## One raise and one repeat

[Mixed.lean](Mixed.lean) proves `left_iff`, `right_iff` and
`both_iff` for positive cost lists. The two outer centres
occur together exactly when each list is a singleton. Theorems
`middle` and `middle_block` give the shared middle interval at
fixed total repeat cost. Theorems `centres` and `offsets`
compute the three square rules for one raise and one repeat.

[MixedExample.lean](MixedExample.lean) computes the omission
product gcd at a particular width for budget 189. Theorems
`target`, `earlier`, `later` and `next_divisor` prove the
two reflected hit tests and the strict win among the 17 positive
splits. The [full comparison](../mixed_checks.py) includes
12,213 other leading partitions, outside this Lean calculation.

Run `lake env leanchecker --fresh Mixed` and
`lake env leanchecker --fresh MixedExample` after building.
The [proof at large heights](../MIXED.md), including the
probability estimates and choice of residues, is a written argument.

## Two raises and one repeat

[DoubleRaise.lean](DoubleRaise.lean) gives the four centres in
`centres`. Theorems `shortfall`, `first_iff`, `first_second`
and `first_middle` classify rivals using the upper centres.
Theorem `identify` recovers both raises up to order and the
singleton repeat from the four centres. For equal raises,
`identify_equal` uses the position of the first centre since
the second stretch has length zero.

[DoubleExample.lean](DoubleExample.lean) checks all 100 splits at
the chosen width for budget 252. Theorems `mem_choices`, `target`,
`census`, `unique` and `next_divisor` establish the enumeration,
the four divisibility counts, the unique split avoiding both 5
and 7, and the two smallest divisors in this family.

Run `lake env leanchecker --fresh DoubleRaise` and
`lake env leanchecker --fresh DoubleExample` after building.
[Python](../double_checks.py) checks the comparisons with all
other leading partitions and the limit on one prime test.
The estimates and choice of primes in the [general argument](../DOUBLE.md)
remain a written proof.

## Two raises and two repeats

[Paired.lean](Paired.lean) proves the five canonical centres and
identifies the two cost lists, including equal pairs.
[PairedOffsets.lean](PairedOffsets.lean) proves `samples` using
five raw offset readings. The positions depend on the proposed
target. The rival may have any positive cost lists of the same total.
[PairedSharp.lean](PairedSharp.lean) proves `sufficient` and
`necessary`. If each pair has smaller size at least two and gap
at least two, every identifying set needs at least five readings.

[PairedExample.lean](PairedExample.lean) proves the enumeration
of all 330 paired splits at 252 twos. At the chosen pair count,
`census` and `unique` show how the tests at 5, 7 and 19 leave
only the raises 5 and 5 with repeats 6 and 5.
Theorems `target` and `next_divisor` give 16,384 and 1,146,880.

After `lake build`, run `lake env leanchecker --fresh` with one
module name at a time. The modules are `Paired`, `PairedOffsets`,
`PairedSharp` and `PairedExample`. The [prime-test minima](../paired_example.py)
and [full survey](../paired_checks.py) are Python calculations.
The [asymptotic proof](../PAIRED.md) is a written argument.

## General bounds on geometric readings

[Readings.lean](Readings.lean) combines the proofs for arbitrary positive
cost lists at fixed height and surplus. The positions may depend on the
proposed target. All leading candidates are eligible rivals. Agreement
means that the two cost lists match up to permutation.

- `sufficient` proves the upper bound of $h+v+1$ with a positive
  number of repeats, and $h$ otherwise. [ReadingRaises.lean](ReadingRaises.lean)
  recovers the raises and total repeat cost, [ReadingRepeats.lean](ReadingRepeats.lean)
  recovers the individual repeats, and [ReadingPure.lean](ReadingPure.lean)
  saves a reading when there are no repeats.
- `exact_separated` uses [ReadingSharp.lean](ReadingSharp.lean) to
  prove necessity for lists whose sorted entries start at two or higher
  and have gaps of at least two. `worst_case` uses
  [ReadingFamily.lean](ReadingFamily.lean) to give targets attaining
  the bound at every surplus at least $h(h+1)+v(v+1)$ that fits the
  height, with $h+v>0$.
- `exact_equal` and `exact_ones` cover uniform costs with at least
  two operations on each side. [ReadingTies.lean](ReadingTies.lean)
  gives the minimum four at size two or higher.
  [ReadingOnes.lean](ReadingOnes.lean) gives two at size one.
- `same_budget` proves that the gap between two minima at the same
  budget with the same counts can grow without bound.
  `example_324` gives the exact minima seven and four at 324 twos.

Run `lake build` and `lake env leanchecker --fresh Readings`.
The [finite survey](../reading_checks.py) independently computes
the minima for every budget from 1 through 189. See the
[illustrated argument](../READINGS.md).

## Exact minima and height

[ReadingMinimum.lean](ReadingMinimum.lean) collects the results for
[the exact reading problem](../MINIMUM.md). Run `lake build` and
`lake env leanchecker --fresh ReadingMinimum`.

- [ReadingCuts.minimum_iff](ReadingCuts.lean) equates the minimum
  with the shortest sorted list passing the independent raise and
  repeat tests for every possible repeat total.
- [ReadingWindows.recovers_iff and minimum](ReadingWindows.lean)
  characterise all successful sets at fixed raises and repeat total.
  The executable `windows` function gives disjoint cap intervals.
- [ReadingRectangle.unique_iff](ReadingRectangle.lean) gives the
  four inequalities for a unique bounded multiset with fixed sum.
  [ReadingCounts.lean](ReadingCounts.lean) proves the possible
  counts, residual interval update, exchange test and
  `unique_blocks_iff` for the raise blocks.
- [ReadingSlopes.possible](ReadingSlopes.lean) gives the integer
  slope test for existence of a repeat list at a proposed total,
  including the final segment to that total.
- [ReadingHeight.lean](ReadingHeight.lean) proves the forced middle
  reading, and the decrease from three to two for a unit raise
  and a repeat of size $d\ge2$. [ReadingStable.lean](ReadingStable.lean)
  proves stabilisation from height $2r-1$ and gives a counterexample
  to a universal $2r-2$ threshold.
- `threshold` combines [ReadingJump.lean](ReadingJump.lean) and
  [ReadingJumpUpper.lean](ReadingJumpUpper.lean) to give the exact
  minimum for $[a,a],[b,b+1]$ with $a,b\ge2$. The theorem
  `opposite` gives both directions of change at surplus 15.

The [written argument](../MINIMUM.md#the-minimum-as-a-shortest-path)
connects the local tests to the compressed graph. The [Python search](../reading_minimum.py)
is checked by [independent enumeration](../minimum_checks.py).

## How the minimum varies with height

[ReadingProfile.lean](ReadingProfile.lean) gathers the
[one-step theorem](../HEIGHTS.md). Run `lake build` and
`lake env leanchecker --fresh ReadingProfile`.

- [ReadingChange](ReadingChange.lean) defines the two fixed-total
  problems. [ReadingSplit](ReadingSplit.lean) extracts them from
  any certificate. [ReadingPlateau](ReadingPlateau.lean) shows
  when one extra reading suffices to determine both totals.
- [ReadingTransport](ReadingTransport.lean) removes clipping
  losses from the early equations. [ReadingExtension](ReadingExtension.lean)
  carries a surviving rival to greater heights. [ReadingMotion](ReadingMotion.lean)
  proves `monotone`, `exceptional` and `no_oscillation`.
- [ReadingReverse](ReadingReverse.lean) constructs transfers back to
  sufficiently tall staircases. [ReadingEven](ReadingEven.lean) supplies
  the even-surplus examples. [ReadingDeadline.settled_iff](ReadingDeadline.lean)
  gives the exact universal stabilisation threshold at every surplus.
- [ReadingLocation](ReadingLocation.lean) isolates the sole possible
  increase. [ReadingProfile.changes and two_evaluations](ReadingProfile.lean)
  prove the possible directions, size and location of a change and
  the shortcut for computing the profile.

The [profile calculator](../reading_profile.py) and
[finite checks](../profile_checks.py) are Python programs.

## Worked examples and local identities

- [SpectrumExamples.lean](SpectrumExamples.lean) checks the recurrence
  on zero and full budgets, a mixed grid, all ten nonzero period counts
  at twelve pairs and six twos, and the two spacings at 1,301. The
  kernel computes the results from the formula without listing the words.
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
