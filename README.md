# The geometry of prime sums

[**Read the interactive note at PolyLabs Research**](https://polylabs-research.net/prime-geometry) · [Proofs](THEORY.md) · [Python verifier](check.py)

Write **161** as 11 + 17 + 29 + 41 + 59 + 2 + 2. Trade 11 and a 2 for 13, then 17 and the other 2 for 19. Now there’s no 2 left to turn 29 into 31. Can you get every starting term back after two turns?

[![Two walks through five pairs. At 161 no start returns after two turns. At 163 the choices 10101 and 01010 return.](figures/two-turns.svg)](https://polylabs-research.net/prime-geometry#walk)

A turn visits **(11, 13), (17, 19), (29, 31), (41, 43), (59, 61)** in order. Choose one member of each pair. A lower member (`0`) goes up if a 2 is available. An upper member (`1`) comes down and releases a 2. Each successful exchange follows an edge of a five-dimensional cube.

At 161, we can afford at most two upper choices. That leaves 1 + 5 + 10 = 16 corners. At **163**, a third 2 opens another ten corners. Exactly two starts now return, alternating between heights two and three. [Try both walks →](https://polylabs-research.net/prime-geometry#walk)

## Main research goal · Can the geometry explain the prime-counting error?

Start with the squares from $0^2$ to $k^2$. Subtract pairs at least two positions apart and take the least common multiple of the differences. Call it $R_k$. Its logarithm follows the line $3k$. **How far can it wander?**

[![The error relative to the square-root log-squared bound falls from 1.410 at height four to 0.840 at five.](figures/staircase-error.svg)](STAIRCASE-RH.md)

Lean proves that **the Riemann hypothesis is equivalent** to the following statement about these square differences.

$$
|\log R_k-3k| < \sqrt{k}(\log k)^2 \qquad\text{for every integer } k\ge5.
$$

Height four fails the bound. A second theorem shows that it suffices to establish the inequality at the square heights $9,16,25,\ldots$. Our goal is to prove that bound directly from the geometry, a step that remains open here.

[Read the proof and the next question](STAIRCASE-RH.md) · [Lean criterion](analytic/StairSharp.lean) · [Square heights](analytic/StaircaseAnalysis.lean) · [Build and verify](analytic/README.md)

## Can we use just one pair of intervals?

**Yes, if we give the first interval double weight.** Choose a square $N=m^2$. Add twice the log of each prime in $(N/5,N/4]$. Subtract the log of each prime in $(N/4,N/3]$. How far can the result stray from $N/60$?

[![At 144, add the logarithms of 29 and 31 twice and subtract the logarithms of 37, 41, 43 and 47 once. The result is 3.733 below the reference value.](figures/first-intervals.svg)](FIRST-PAIR.md)

Lean proves that an error of order $O(m\log^2m)$ for this single comparison is **equivalent to RH**. The bound itself remains open. The proof also explains why equal weights can miss a growing oscillation in an increasing curve. For the actual primes, we prove cancellation when we alternate the comparisons across smaller heights.

[Read the first-pair proof](FIRST-PAIR.md) · [Prime intervals in Lean](analytic/FirstIntervals.lean) · [Why the weights matter](analytic/FirstSeparation.lean) · [Finite checks](first-pair.csv)

## Can overlapping smaller intervals isolate the first comparison?

**Yes, up to a controlled error.** Add the alternating sum at half height and subtract the one at one third. The first comparison survives, the next two disappear and every other row lies in at least two original intervals.

[![Weights at three heights cancel from quotient 6 through 11. After the first comparison, the next surviving row has quotient 12.](figures/interval-overlap.svg)](INTERVAL-OVERLAP.md)

We can also increase the number of copies removed. Put $L=1+\lfloor\log m\rfloor$. At height $m^2$, Lean reduces the question to a signed sum on **just the rows $m<j\le m^2/(15L)$**. Each belongs to at least $2L$ original copies. The required $O(m\log^2m)$ estimate on this shrinking fraction of rows remains equivalent to RH.

[See how the overlaps work](INTERVAL-OVERLAP.md) · [Three heights in Lean](analytic/OverlapFilter.lean) · [Growing overlap in Lean](analytic/OverlapCore.lean) · [Reproduce the examples](interval_overlap.py)

## What do a divisor and its double have in common?

Every even multiple of 11 is also a multiple of 22. When both divisors are present, their weights cancel on **every even column**. At cutoff 16 the second weight falls outside the sum. The gap leaves one complete family at spacing 22, which we know how to bound.

[![Four pairs cancel at cutoff 16. Three complete families remain at spacings 22, 26 and 30.](figures/fold-strips.svg)](FOLD.md)

Lean proves we can account for all even columns across every strip together. Using new area corrections, we can now restrict the lattice to **odd rows and odd columns simultaneously**. The remaining signed estimate is equivalent to RH. An independent proof of that estimate is still missing.

[Follow the doubling calculation](FOLD.md) · [Odd axes in Lean](analytic/FoldCriterion.lean) · [Removing several progressions](FOLD-SIEVE.md) · [Check the examples](fold_checks.py)

## Can neighbouring rows explain the cancellation?

Take the remaining prime-power rows and put each beside its neighbour. In our largest single-endpoint example, the pairs save just **496 out of 5,984,557** in total magnitude. Why so little?

[![Two corrections remove most of the area. Consecutive pairs save very little compared with keeping all the signs.](figures/row-cancellation.svg)](ROWS.md)

Each pair contains an even index. Its weight vanishes unless that index is a power of two. Lean bounds the total saving for any choice of disjoint pairs. It also proves that we can account for the area and discard **every even row** and the first $1+\lfloor\log m\rfloor$ positions. The remaining signed estimate over odd prime powers is equivalent to RH and remains open.

A separate paper proof rules out estimating the sum by taking magnitudes of consecutive groups even when their widths grow like $D^{1/2-\varepsilon}$, where $D$ is the divisor cutoff and $0<\varepsilon<1/2$ is fixed.

[Two corrections and the signed estimate](ROWS.md) · [Odd rows in Lean](analytic/RowCriterion.lean) · [Wider groups on paper](ROW-CORRECTED.md) · [Check the examples](row_checks.py)

## How far can the geometry take us on its own?

The [surviving comparison](#can-a-single-surviving-class-detect-rh) counts primes up to two endpoints. When they coincide, we have just one prime error to control. This happens on **about 77.15% of the levels** in the limit over complete blocks. The blue runs below show where the endpoints separate.

[![The endpoints coincide except on two runs. A shaded interval marks a band where just one prime error remains.](figures/direct-levels.svg)](DIRECT-LEVELS.md)

A complete block of lattice points under the curve $jk=n$ costs at most $1+\log n$ after centring. Lean verifies that we can afford all the blocks we remove. In the largest example, the original endpoint is **243,062,439,727**, but the remaining sum uses prime powers only through **5,935**. The weights still depend on much larger regions. **Bounding the signed remainder is equivalent to RH and remains open.**

[Follow the calculation](DIRECT.md) · [Lean equivalence](analytic/DirectCriterion.lean) · [Why two runs appear](DIRECT-LEVELS.md) · [Why the shaded bands suffice on paper](DIRECT-WINDOW.md)

## Can a single surviving class detect RH?

**Yes.** Subtract successive counts on nested prime intervals and group the widths by how many factors of two they contain. At every sufficiently large height, one class retains just one width. Its entire reading survives in the common term and at most the last two depths.

[![At the first height the surviving width gives one prime error. At level 30 it gives twice one error minus another.](figures/nest-class.svg)](NEST-CONVERSE.md)

Write $E(n)=\theta(n)-n$, where $\theta$ sums the logarithms of primes. The selected width gives two endpoints $V\le y$. Count prime logarithms once through $V$ and twice on $(V,y]$. Lean proves the following [equivalence](analytic/NestSharp.lean) for the error as $m$ grows.

$$
|2E(y)-E(V)|=O(m\sqrt{\log m})\quad\Longleftrightarrow\quad\mathrm{RH}.
$$

Our original budget for all classes would allow only $O(m/\log m)$ for the same reading. We can now focus on the more generous allowance in the display. **Proving that bound remains open.**

[See the cancellation and compare two scans](NEST.md) · [How to select the endpoints](NEST-CONVERSE.md) · [Conditional bounds in Lean](analytic/NestConverse.lean) · [Check the examples](nest_class.py)

## Can repeated endpoints close the gap?

**At denominator 2,560, two terms cancel exactly.** Widths 512 and 2,560 use the same prime error with coefficients $+384$ and $-384$. Both are in class 9. At 4,096 four coefficients also sum to zero, but they sit in four different classes.

[![Two terms vanish in class 9. Four classes survive separately. In the two scans, merging equal endpoints cuts the estimated cost by about 80%.](figures/repeat-endpoints.svg)](REPEAT.md)

Lean proves that only repeated doublings of a band endpoint can survive in the interior. In the two scans, merging equal endpoints reduces the upper bound by about 79% and 81%. A paper proof reduces the loss from four powers of $1+\log K$ to one. Removing the last factor requires information about how the errors at different endpoints are related. **The uniform class bound remains open.**

[See the examples](REPEAT.md) · [Growth estimates on paper](REPEAT-BOUNDS.md) · [Doubling rule in Lean](analytic/RepeatSparse.lean) · [Worst-case test in Lean](analytic/RepeatCost.lean) · [Numerical checks](repeat_checks.py)

## Can one class force a large error?

**Some classes contain just one width.** In both scans, class 17 contains only 131,072. Its two contributions almost cancel, leaving less than half a percent of our target. Can we rely on that as the height grows?

[![Width 131,072 sits above the endpoint and below the width limit at both heights. Two signed contributions of about 12% leave less than 0.44% of the target.](figures/class-endpoint.svg)](CLASS.md)

Lean proves that the complete alternating sums together cost a vanishing fraction of the target. At arbitrarily large heights the surviving part of one class measures a single prime-counting error. We have a necessary estimate there and a sufficient test across a longer list of endpoints. **Boundedness of the combined class totals remains open.**

[Read the argument](CLASS.md) · [Equivalent endpoint test](analytic/ClassBound.lean) · [Necessary estimate](analytic/ClassTest.lean) · [Sufficient estimate](analytic/ClassSufficient.lean) · [Numerical checks](class_checks.py)

## Can the widths cancel each other?

Taking a separate magnitude at every width eventually costs more than the target in both scans. Instead write each width as $2^k$ times an odd number and keep the signs until each class has been added. Only 18 classes occur in these examples.

[![Charging individual widths exceeds the target in both scans. The cost after grouping by the power of two stays below it.](figures/common-shifts.svg)](COMMON.md)

**We can recover the original reading without waiting for a sign reversal.** Take the change over one half-period at each width. The sum is exactly minus twice the starting value. Lean also proves that different classes are orthogonal under one finite average of common shifts. The remaining challenge is a uniform estimate at the starting point.

[Read the proof](COMMON.md) · [Half-period identity](analytic/CommonHalf.lean) · [Mean squares](analytic/CommonMean.lean) · [Direct test for the first group](analytic/CommonCentre.lean) · [18 signed classes](common-half.csv)

## Where do the larger rows cancel?

For the rows above $m$, we can pair hits of opposite sign at each width. Any unmatched hit lands in a band of at most five rows once $m$ is at least twice the largest width. Complete periods cancel, so the total cost of these leftovers stays small even over a long wait.

[![Taking one magnitude per pair costs about 75% of the target. Summing across all quotient ranges at each width brings it below 8% in both examples.](figures/upper-pairs.svg)](UPPER.md)

**Where we take absolute values matters.** At the first reversal, keeping the same shift for every width gives bounds of 13.48% and 7.45% of $m(\log m)^2$ for the entire larger-row change in two scans. Lean proves the formula and controls the leftovers uniformly. A general bound for the complete pairs is open.

[See the paired sums](UPPER.md) · [Uniform error](analytic/UpperSaving.lean) · [Bound at a common shift](analytic/UpperWeights.lean) · [Measured steps](upper-examples.csv) · [Interval tests](upper-spans.csv)

## Which rows matter when the sum crosses zero?

A sliding set of weights on the prime rows must eventually reverse a nonzero sum for the relocated first group. **How much can one step change it?** At height $m^2$ we can now control every step on the first $m$ rows, even if we take absolute values row by row.

[![The rows above m contribute 91.7% and 92.2% of the absolute cost by band on the final step in two examples.](figures/reversal-rows.svg)](REVERSAL.md)

The proof counts how often a quotient returns to a given residue. Lean shows that the cost through $m$ becomes negligible on the target scale, uniformly in the offset. The result extends beyond $m$. Bounding the entire signed change up to the first reversal remains open.

[Read the proof](REVERSAL.md) · [Counting theorem](analytic/ReversalCount.lean) · [Uniform estimate](analytic/ReversalWindow.lean) · [Measured costs](reversal-examples.csv)

## Can the overlapping weights force a sign change?

Choose a square $N=m^2$. At each row $j$, the prime error increases by $\log j-1$ if $j$ is prime and by $-1$ otherwise. Several intervals can give that row different weights. Add their weights first, then ask what happens if we shift the weights by one position while keeping all the prime rows fixed.

[![The first combined sum changes sign at shift 3. The second changes sign at shift 1.](figures/mix-reversals.svg)](MIX.md)

**A nonzero sum for the relocated first group must reverse sign.** Lean proves this by averaging pairs of shifts, one for each width in the weights. Every row cancels in the same average. The two checked examples reverse after just three positions and one position respectively.

To bound the starting sum it suffices to bound the signed change up to the first reversal. We have an exact formula for that change using the prime intervals that crossed a boundary. A uniform estimate for it remains open.

[Read the argument](MIX.md) · [Sign reversal in Lean](analytic/MixTranslate.lean) · [Boundary formula](analytic/MixBoundary.lean) · [Both scans](mix-examples.csv)

## What happens before the second copy arrives?

At $m=69{,}694{,}507$, a single weight applies to **209,093,893 rows** of the first shifted group. Their sum depends on just two values of the prime error.

[![In both examples the second copy arrives after 285 quotients. The first band lasts at least that long.](figures/front-interval.svg)](FRONT.md)

Lean proves that for all sufficiently large heights the entire interval before the second copy enters has one weight. We can replace it using rows below it at a cost negligible compared with $m(\log m)^2$. Bounding the signed sum remains open.

[Read the proof](FRONT.md) · [Spacing theorem](analytic/FrontInterval.lean) · [Replacement theorem](analytic/FrontBound.lean) · [Two checked intervals](front-examples.csv)

## Can we read the first group using only smaller rows?

**Yes, with a total error that becomes negligible on the target scale.** At $m=131{,}072$, four groups originally reach as high as row 95,443,717. We can replace all four using the first 5,965,232 rows. The last retained group already fits there.

[![Four original intervals share a much smaller upper endpoint after shifting.](figures/shift-window.svg)](SHIFT.md)

Lean proves that the sum of the absolute replacement errors divided by $m(\log m)^2$ tends to zero. The unpaired bound is equivalent to the same bound on this smaller set of rows. Combining all copies of each row still leaves too much error if we charge those rows separately. Controlling the signed sums within groups remains open.

[See how the move works](SHIFT.md) · [Error estimate in Lean](analytic/ShiftLimit.lean) · [Row cutoff](analytic/ShiftWindow.lean) · [Two criteria](analytic/ShiftCriterion.lean) · [Why the signs matter](SHIFT.md#can-a-larger-constant-rescue-the-rowwise-estimate) · [Checked examples](shift-examples.csv)

## How far can we get without pairing?

**We can bound the final groups at every height.** The intervals share endpoints, so their upper bounds add up to a single endpoint estimate. Through $m=131{,}072$, this argument covers 98.71% of the individual stretches in the scan.

[![At 9,497 two early groups still need an estimate. At 131,072 four early groups and one late group remain.](figures/combined-cut.svg)](COMBINED.md)

Lean proves that a bound on the remaining groups would give the full unpaired bound and imply RH. That part remains open. We also prove why taking absolute values row by row fails even in the very first band.

[See the proof and examples](COMBINED.md) · [Uniform tail estimate](analytic/CombinedTail.lean) · [Shortened criteria](analytic/CombinedCore.lean) · [Rowwise obstruction](analytic/CombinedBarrier.lean)

## How much cancellation do we have to keep?

At $m=654$, two stretches contribute about $-2{,}429$ and $+2{,}381$. Count their sizes separately and the cost is about $4{,}810$. Add them first and it falls to **less than 49**.

[![The two stretches reinforce each other at 602 and nearly cancel at 654. At 920 pairing brings the relative cost down from 1.435 to 0.250.](figures/stretch-pairs.svg)](STRETCHES.md)

We found **12 failures** of the proposed $m\log m$ bound when we counted stretches separately. We then paired consecutive stretches in late groups and kept the early readings unchanged. All 1,008,821 complete groups through $m=131{,}072$ passed. Lean proves that a bound with one constant at all heights would imply RH. That step is open.

[Read the argument](STRETCHES.md) · [Lean bound](analytic/StretchBound.lean) · [Sufficient estimates](analytic/StretchCriterion.lean) · [Twelve exceptions](stretch-exceptions.csv) · [The summed test](STRETCHES.md#which-estimate-should-we-try-to-prove)

## Where do neighbouring bands cancel?

At $m=602$, one group contains 209 weighted changes of prime log density. Their absolute values add to about 1.17 million. **Their signed sum is about 3,587.** This was the largest reading relative to $m\log m$ in the scan.

[![The largest normalised reading occurs at m = 602. The cumulative weight changes sign once, but both stretches contribute positive subtotals.](figures/neighbour-peak.svg)](NEIGHBOURS.md)

Lean proves that beyond an explicit cutoff, we can discard group averages and compare neighbouring densities. A uniform bound of $C m\log m$ on every complete group, using the original signed reading for the early groups, would imply RH. All 445,620 complete groups through $m=65{,}536$ passed with $C=1$. The general estimate remains open.

[See the proof and examples](NEIGHBOURS.md) · [Equivalent signed criterion](analytic/NeighbourCriterion.lean) · [Sufficient local bound](analytic/NeighbourTarget.lean) · [Checked peaks](neighbour-peaks.csv)

## Does excess growth get paid back?

From square height 64 to 144, **four consecutive strips all grow faster than predicted**. The next strip need not compensate for the last one. But grouping rows by the integer quotient of the final height and the row number gives a cancellation theorem that Lean proves without RH.

[![At 144, the remaining rows lie in the first 48. Three pairs of adjacent intervals capture the leading terms.](figures/strip-pairs.svg)](STRIP-PAIRS.md)

The remaining signed comparison uses a fraction of rows tending to $1-\pi/4$, about **21.46%**. At height $m^2$ it suffices to control just the first $\lfloor m/4\rfloor$ pairs. The uniform bound for these pairs remains open here.

[Read the cancellation argument](STRIP-PAIRS.md) · [Lean reduction](analytic/PairTail.lean) · [Weighted squares](analytic/PairMoment.lean) · [Replay the finite checks](strip_checks.py)

## How many pairs still need a bound?

Group the pairs into batches of 1, 2, 4, 8 and so on. Their intervals get shorter as the indices grow. At $m=16{,}384$, we can now set aside 3,923 of the 4,096 pairs in the signed sum.

[![The signed sum keeps 173 pairs. In the finite experiment both the staircase and prime sums have their largest normalized early block starting at pair two.](figures/dyadic-blocks.svg)](DYADIC-MOMENTS.md)

**Lean proves that we can count primes alone.** Replacing the staircase by sums of logarithms of primes changes the retained comparisons by only $O(m)$ in total, even with absolute values. Bounding the remaining signed sum by $O(m\log^2m)$ is equivalent to RH. A uniform bound on the weighted squares in each early block would suffice. That estimate remains open.

[See the proof and finite scan](DYADIC-MOMENTS.md) · [Shorter criterion](analytic/MomentCut.lean) · [Prime sums in Lean](analytic/PrimeSigned.lean) · [Block maxima](dyadic-blocks.csv)

## Can the budget predict the shortest repeat?

Eight and nine spare twos give the same answer. The rule for the longest wait repeats every **360,360 pairs**. Give the walk a tenth two and the repeat drops to **720**. Why does a larger budget make the rule so much shorter?

[![At nine twos only losing candidates need the extra factor of seven. At ten, six differences of squares predict a 720-pair repeat.](figures/periods.svg)](PERIODS.md)

Ten is a triangular number, 1 + 2 + 3 + 4. List the squares from 0² to 4², skip neighbouring entries, and take the least common multiple of all remaining differences. [The same shortcut works at every triangular budget](PERIODS.md#a-direct-rule-for-triangular-budgets). For other budgets the calculator checks which divisors affect the winning formula.

[Read the argument](PERIODS.md) · [Predict a period](periods.py) · [Lean proofs at six and ten twos](lean/PeriodCheck.lean)

## Which budgets keep the full period?

The combined period tracks every candidate formula. Sometimes the winner repeats sooner. Of the first 105 budgets this happens at just **9, 26 and 27**.

[![The first 105 budgets. Nine loses a factor of seven. Twenty-six and twenty-seven each lose a factor of three. The blue column always keeps the full period.](figures/losses.svg)](LOSSES.md)

The blue column starts 2, 4, 7, 11, 16, … Each budget is one above a triangular number. [The full period survives in every row of this column](LOSSES.md#one-above-a-triangular-budget), even beyond the chart.

[Why a factor disappears](LOSSES.md) · [Survey and witnesses](losses.csv) · [Comparison theorem in Lean](lean/Visibility.lean)

## Are 9, 26 and 27 the only exceptions?

The [extended survey](losses-extension.csv) finds no more through **120 twos**. A [written argument](BAND.md) rules out exceptions in a growing interval above each sufficiently large triangular budget. In particular, any fixed number of extra twos can give only finitely many exceptions. The rest of each row is still open.

[![At 107 twos two offsets match the width modulo 19 in one list and only one does in the other.](figures/band.svg)](BAND.md)

[Read the argument](BAND.md) · [Replay the checks](extension_checks.py) · [Final implication in Lean](lean/Exposure.lean)

## Where does the shared square pattern end?

At 111 twos, all 65 leading partitions follow the same square pattern at positions 6, 7 and 8, measured from their own centres. At 112 only position 7 remains. At **113** the last shared position disappears. Group the partitions by centre and each group still has seven positions in common.

[![Three shared positions at 111, one at 112 and none at 113. The nine groups at 113 still overlap.](figures/core.svg)](CORE.md)

[Find the exact boundary](CORE.md) · [Check a budget](square_core.py) · [Sharp bound on surviving runs in Lean](lean/SquareOffsets.lean)

## Can the overlapping groups preserve the full period?

At **26 twos** every neighbouring pair shares a square position. All pairs and triples of consecutive groups keep their full periods. Combine the first four groups and a factor of three disappears. Move the same four-group window one place and the factor returns.

[![At 26 twos the six groups overlap. Only the first of the three four-centre blocks loses a factor of three.](figures/overlap.svg)](OVERLAP.md)

[Why the chain fails](OVERLAP.md) · [Check the comparisons](overlap_checks.py) · [Lean proofs of the bounds](lean/OverlapBounds.lean)

## Do two shared positions protect the period?

The survey now reaches **190 twos**. All 136 nontriangular budgets where neighbouring groups share at least two positions keep the full period. The only shorter periods found are still at 9, 26 and 27.

[![The last budgets in each row line up by overlap. All three exceptions appear in the first two columns.](figures/range.svg)](RANGE.md)

[The conjecture and a new partial proof](RANGE.md) · [New witnesses](losses-range.csv) · [Replay the checks](range_checks.py) · [Comparison lemmas in Lean](lean/TwoPositions.lean)

## What can a shifted square stretch tell us?

At **19 twos**, only one of twenty candidates needs the full factor of 121. Its ordinary square run lasts just two positions. Move the square index along by one and five positions line up. The highlighted numbers show that the winner changes when we try to shorten the period by a factor of 11.

[![At 19 twos the five shifted squares recover the only candidate carrying 121. Its divisor rises from 1,980 to 21,780 and another candidate wins with 2,640.](figures/displaced-19.svg)](DISPLACED.md)

Across all 190 budgets, the candidates with a square stretch covering at least half the positions, rounded down, retain the full combined period. This tests which candidates supply the prime powers. Whether those powers remain visible when the candidates compete is a separate question.

[The argument near the end of a row](DISPLACED.md) · [Survey](displaced.csv) · [Shift identities in Lean](lean/Displaced.lean) · [Two minima in Lean](lean/DisplacedExample.lean)

## How much of the square pattern can we discard?

At **64 twos**, the list spans only 117, yet three entries together force a factor of 2,187 in its period. The two candidates that supply this power both have a longest square stretch of five positions out of eleven. Requiring six loses a factor of three.

[![The adjacent offsets 27 and 0 save seven factors of three together. The offset 108 saves seven at one width and six at another.](figures/half.svg)](HALF.md)

Keeping stretches of at least half the list, rounded down, preserves the combined period through **702 twos**. The general argument covers 2 and all primes above the staircase height. The first failure involves an extra power of three. The separate survey of the winning formula still ends at 190.

[Read the argument](HALF.md) · [702 budgets](half.csv) · [Replay the checks](half_checks.py) · [Lean proofs](lean/HalfLength.lean)

## Where does the half-length rule first fail?

At **44,404 twos**, only one candidate supplies the full factor of $3^{15}$. Its longest square run lasts 147 positions. The cutoff requires 149. A retained candidate preserves both distances to the pair. The next entry changes how many factors of three can be saved.

[![The discarded candidate has a gap of 545. The retained one has a gap of 543, divisible by three.](figures/cutoff.svg)](CUTOFF.md)

The combined period loses exactly a factor of three. A second example at **293,445** loses a factor of five even though the retained list matches all three offsets exactly. The first-loss claim uses a finite search. The two failures have written proofs with selected steps checked in Lean.

[Why the cutoff fails](CUTOFF.md) · [Search the triples](cutoff_search.py) · [First example in Lean](lean/FirstCutoff.lean) · [Classification in Lean](lean/Cutoff.lean)

## How few different costs can preserve the period?

Keep every candidate built from **at most 15 different types of raise or repeat**. The [first argument](SPARSE.md) shows how to do this by protecting selected positions. At 8,777 twos, four types suffice to keep the power of five in the figure.

[![At 8,777 twos the number of distinct costs falls from sixteen to four. The marked triple still supplies five to the eighth power.](figures/sparse.svg)](SPARSE.md)

Each size counts once per list, however many times we use it. At 32 twos, two types already fail. That raises a natural question. Could three types always suffice?

[Read the proof](SPARSE.md) · [Regroup the lists](sparse.py) · [Replay the checks](sparse_checks.py) · [Local lemmas in Lean](lean/Sparse.lean)

## Are three cost types enough?

Three work through **2,992 twos**. One more two changes the answer. To keep the full power of three, the repeats must cost exactly 66 and use at least three sizes. The extra unit has to go on a raise, introducing a fourth type.

[![At 2,993 twos, extending a repeat changes a neighbouring step from 121 to 123. A unit raise keeps 121 and the twelfth power of three.](figures/types.svg)](TYPES.md)

From **2,993 through 3,002**, keeping only three types loses exactly one factor of three. A new written proof gives **four as the smallest universal limit** for the combined divisor period. The proof uses finite checks and awaits independent review. The shortest period of the winning formula remains a separate question.

[The first loss](TYPES.md) · [Why four suffice](FOUR.md) · [Lower powers](FOUR_BASE.md) · [Search](three_types.py) · [Construction](four_types.py) · [Obstruction in Lean](lean/ThreeTypes.lean)

## Do four types still give the longest wait?

At **54 twos and 149 pairs**, keeping four types cuts the predicted wait from 31.5 quadrillion turns to 21.2 quadrillion. The shortest repeat of the formula stays exactly the same. The lost candidate wins again after every full repeat.

[![All 300 leading partitions can win at 54 twos. Four types retain 298, losing the winners at 149 and 256 pairs.](figures/winners.svg)](WINNERS.md)

This is the first budget where four types fail. **Every one of the 300 leading candidates wins strictly at some width.** The [general argument](WINNERS.md#why-no-fixed-limit-works) shows why no fixed type limit works across all budgets.

[Read the proof](WINNERS.md) · [Offline explorer](winners-54.html) · [All 300 widths](winners-54.csv) · [Verify the results](winner_checks.py) · [Two strict wins in Lean](lean/FiveTypes.lean) · [Type bound in Lean](lean/TypeBudget.lean) · [Recovering the geometry from polynomial roots](ROOTS.md)

## Can every leading partition win?

From **10 through 190 twos**, every leading partition wins outright at infinitely many widths. At 189 that gives 12,230 different winners. Across all 190 budgets only three leading partitions never win. Two occur at budget 5 and one at 9.

[![At 26 twos a partition wins with divisor 48 where a step of one third of the period leaves it unchanged. Where the divisor changes from 8,748 to 2,916 a rival already wins with 4.](figures/winning.svg)](ALL-WINNERS.md)

At 26 and 27 every candidate wins somewhere, even though the winning formula loses a factor of three from the period. A [new argument for several square centres](CENTRES.md) proves wins for any fixed number of repeats with no raises in every sufficiently large row. The case of arbitrary raises and repeats remains open.

[The three exclusions](ALL-WINNERS.md) · [Winning progressions](winning-widths.txt) · [Check a partition](winning_checks.py) · [One winner within each group](ALL-WINNERS.md#one-exact-winning-residue-inside-every-group) · [Identities in Lean](lean/CentrePrice.lean)

## Can a large raise and a large repeat win together?

At **189 twos** raise the nine largest sizes by one and repeat nine. The resulting divisor is 92,160. Move the split left and a factor of 23 survives. Move it right and a factor of 11 survives. At this pair count the equal split beats **all 12,229 rivals**.

[![The split 9 and 9 has one hit at each prime. Moving the boundary to eight adds a second hit at 23 and moving it to ten adds a second at 11.](figures/mixed.svg)](MIXED.md)

A new written argument shows that one raise and one repeat can win at every sufficiently large height whenever both take at least a fixed positive fraction of the height. Lean checks the geometry and the comparison between all 17 positive splits at 189. The asymptotic argument awaits independent review.

[Read the argument](MIXED.md) · [123 more winning widths](mixed-widths.txt) · [Replay the comparisons](mixed_checks.py) · [Three square stretches in Lean](lean/Mixed.lean) · [The two prime tests in Lean](lean/MixedExample.lean)

## What happens with two raises and a repeat?

At **252 twos** there are 100 ways to split the 21 extra twos between two raises and a repeat. At pair counts with remainder 19 modulo 35, just one split avoids both factors 5 and 7. Raise the five largest sizes, then the eleven largest, and repeat five.

[![Of 100 splits only the star at raises 5 and 11 avoids both 5 and 7.](figures/double.svg)](DOUBLE.md)

At the example width this split beats all 35,001 rivals. The written argument covers three costs that each grow at least in proportion to the height, even when the two raises are equal. It awaits independent review. Lean checks the centre identities and the 100-way example.

[Read the argument](DOUBLE.md) · [634 winning widths](double-widths.txt) · [Replay the comparisons](double_checks.py) · [Four square stretches in Lean](lean/DoubleRaise.lean) · [The example in Lean](lean/DoubleExample.lean)

## Can the minimum ever change twice?

**No.** Fix the raises and repeats, then add rows to the staircase. The minimum either stays constant forever or takes a single step of one reading. Only a unit raise paired with a single repeat can make it fall.

[![At surplus 23, four different targets show a drop at height 24, rises at heights 25 or 28, and no change.](figures/reading-profile.svg)](HEIGHTS.md)

If it rises, the first higher value occurs at **$3b+d-2$**, where $b$ is the largest raise and $d$ the largest repeat. This gives the entire profile with at most two minimum calculations. At each surplus we also know the latest possible change, with a target that attains it.

[Read the proof](HEIGHTS.md) · [Calculate every height](reading_profile.py) · [Lean theorem](lean/ReadingProfile.lean) · [Sharp stability bound](lean/ReadingDeadline.lean) · [Replay the checks](profile_checks.py)

## Can we predict the exact number of readings?

Spend 15 extra twos in either of two ways. On a staircase of height 15 both targets need three readings. Add a row and keep the extra costs fixed. One target now needs **two** readings. The other needs **four**.

[![One more row takes the minimum from three to two for a raise of 1 and repeat of 14. For raises 5, 5 and repeats 2, 3 the minimum rises from three to four.](figures/reading-height.svg)](MINIMUM.md)

The gaps and multiplicities need one more input, the staircase height. An exact recurrence finds the fewest readings and where to take them without enumerating the rival partitions. The [height profile](HEIGHTS.md) shows exactly how long this extra input can matter.

[Read the argument](MINIMUM.md) · [Compute the minimum](reading_minimum.py) · [Repeat intervals](REPEAT-WINDOWS.md) · [Lean theorems](lean/ReadingMinimum.lean) · [Check against raw offsets](minimum_checks.py)

## Can the number of operations predict the number of readings?

With $h$ raises and $v$ repeats, **at most $h+v+1$ offset readings** identify a target among all leading partitions. If there are no repeats, $h$ suffice. Both bounds are sharp when all sizes are at least two and the sizes in each list differ by at least two.

[![At 324 twos use three raises and three repeats. Sizes 2, 4 and 6 on both sides need seven readings. Sizes 4, 4 and 4 need four.](figures/readings.svg)](READINGS.md)

**The gap can grow without bound.** With $n$ operations on each side, the lists $2,4,\ldots,2n$ need $2n+1$ readings. Using $n$ copies of $n+1$ on each side spends exactly the same budget and needs four for every $n\ge2$. Lean proves both results.

[Read the proof](READINGS.md) · [Main Lean theorems](lean/Readings.lean) · [Replay 113,208 exact minima](reading_checks.py)

## How many readings identify two raises and two repeats?

**Five readings always suffice.** At 230 twos, raise four rows and six rows, then repeat six and four. Read just positions 3, 4, 6, 15 and 19 of the offset list to distinguish this partition from all 24,841 rivals. Each row in the picture changes a different set of positions. Four readings must miss at least one row.

[![Five rivals change disjoint groups of offsets. Gold marks the five readings that identify raises 4 and 6 and repeats 6 and 4.](figures/paired.svg)](PAIRED.md)

Lean verifies the upper bound for every paired target, including ties. Five are necessary when the smaller cost in each pair is at least two and the two sizes in each pair differ by at least two. We also found strict wins for **2,186 splits** across six budgets. The written argument for large heights assumes that each of the four costs takes at least a fixed positive fraction of the height and awaits independent review.

[Read the argument](PAIRED.md) · [Five readings in Lean](lean/PairedOffsets.lean) · [The lower bound in Lean](lean/PairedSharp.lean) · [Three prime tests in Lean](lean/PairedExample.lean) · [Winning widths](paired-widths.txt) · [Replay the comparisons](paired_checks.py)

## Does the longest wait follow a repeating rule?

With seven twos, the same partition wins at 44 and 1,144 pairs. Look at the centre of the two rows. The blue square repeats, but its number changes from 8 to 16. That number divides the cubic giving the longest wait.

[![At seven twos, advancing by 1,100 pairs repeats the winner. Its divisor takes 2,200 pairs to repeat.](figures/quasi.svg)](QUASI.md)

**Every fixed budget eventually follows a finite set of polynomial formulas.** The remainder of the number of pairs determines which one to use. Even ties settle into a repeating pattern. With seven twos, fourteen cubic formulas cover all widths from 21 onwards.

[Why the formulas repeat](QUASI.md) · [General theorem in Lean](lean/Quasi.lean) · [Exact seven-twos result](lean/Seven.lean) · [Calculator](quasi.py)

## How does the longest wait grow?

With six twos and 72 pairs, the longest first return takes 5,321 turns. At 73 pairs it takes **84,114**. What changes when we add just one pair?

[![Longest return for each width at six twos. 5+1 wins at seven widths. From 73 pairs onward, 3+2+1 always wins.](figures/growth.svg)](GROWTH.md)

The budget sets the growth exponent. Fitting three distinct part sizes costs at least $1+2+3=6$ twos, so six is the first budget with cubic growth. The next jump is at $1+2+3+4=10$. [Lean proves the rule for every fixed budget](lean/Growth.lean). Common divisors explain the jumps between neighbouring widths.

[Read the growth proof](GROWTH.md) · [Find a longest walk](growth.py) · [The last exception at 72](lean/SixMaximum.lean)

## What makes a first return take exactly half as long?

Write **1,301** as the sum of thirteen primes.

$$
11+\mathbf{19}+\mathbf{29}+41+61+73+101+107+139+151+179+193+197.
$$

Change just **19 + 29** to **17 + 31**. We still have 1,301. Keep the pairs and their order fixed. The wait falls from **94 turns to 47**.

[![The same partition 2 + 2 + 1 + 1. Moving one high choice puts the two marks opposite each other on a six-place ring, halving the first return.](figures/spacing.svg)](ELIMINATION.md)

The [general period rule](ELIMINATION.md) explains why. At a blocked start, append a zero and remove all adjacent `10` pairs in one pass. Record where the pairs need to go back. Both starts reduce to the same shorter word. The second spacing pattern repeats after only three steps. [Lean verifies the two sums and first returns](lean/Halving.lean).

How many cycles have each first return? [Lean proves the general counting theorem](lean/Spectrum.lean) for every positive number of disjoint pairs and every budget. The proof shows that the formula counts each turn cycle exactly once. At twelve pairs and six twos, it gives [94 cycles on all 2,510 starts](ELIMINATION.md#all-2510-starts-at-twelve-pairs-and-six-twos). At 100 pairs and 18 twos [Lean proves the maximum](lean/Billion.lean) is **1,190,030,047 turns** and exactly four cycles reach it. A [separate simulator](long_return.cpp) checked one such start at every turn through its first return.

[How to calculate a period](ELIMINATION.md) · [Why the reduction works](STREAMS.md) · [Python calculator](elimination.py) · [Lean proofs](lean/README.md)

## The two-turn rule

Take **n** disjoint pairs two apart and **b** spare twos when all choices are low, with 1 ≤ b ≤ n. Visit each pair once per turn, repeating the same order.

**A two-turn return is possible exactly when 2b > n.** Returning in two turns requires every visit to succeed. If the first turn reaches height *h*, the second reaches *n − h* at the same step. Both must fit at or below the limit, so the path has to stay between *n − b* and *b*. [Read the proof](THEORY.md#the-two-turn-criterion).

## Can the same five primes have two different return times?

Keep **5 + 11 + 31 + 41 + 73 = 161**. This example uses a different set of pairs from the walk above. Pair 5 with 3 or with 7. Keep the other four pairs and the visit order fixed.

[![Choosing 5 from (3,5) gives an alternating ring with a two-turn return. Choosing the same 5 from (5,7) gives a six-turn return.](figures/partner-of-five.svg)](SHORT-RETURNS.md#same-primes-different-return-time)

The [partner-switch proof](SHORT-RETURNS.md#same-primes-different-return-time) covers any odd number of pairs $n\ge 3$ with an alternating start beginning high, no free twos and the same legal switch at an upper position. The first return changes from **2 to n + 1**. [See the Lean theorem](lean/Switch.lean).

## What happens on the third turn?

Back with the original five pairs at 161, start with **31** as the only upper prime. Following the exchanges gives
`00100 → 10010 → 01001 → 00100`. So there is a way back in three turns.
What happens to the other thirteen starts?

[![All 16 starts at 161, grouped by first return. Rotating two opposite marks takes three turns, two separated marks take six, and an adjacent pair takes seven.](figures/three-cycles.svg)](SHORT-RETURNS.md)

Read the five solid places clockwise from the top. A 1 in a dashed place is a spare two. Try rotating the first ring one place clockwise. The hidden 1 moves to the top, so the first pair switches from 11 to 13.

The [working note on short returns](SHORT-RETURNS.md) explains why **two spare twos always give ⌊n/2⌋ + 1 cycles** for $n\ge2$ pairs. It also gives a test for short returns with other budgets. For instance, seven pairs and three twos need at least eight turns, but eight pairs and three twos can return in just three.

## Why can one more pair cut the wait from 38 turns to 13?

Start with seven pairs and three twos in the all-low sum. Spend one two to raise just the second pair. It takes **38 turns** to return. Add an eighth pair, start it low and follow the same rule. Now it takes **13 turns**.

[![With seven pairs a turn jumps seven places around a ring of 38, reaching every position. With eight pairs a turn jumps eight places around 52, reaching every fourth position.](figures/visit-rings.svg)](THREE-TWOS.md)

The ring of individual visits gets longer. A turn now lands on only a quarter of its positions. This drop repeats from $4m-1$ to $4m$ pairs for every $m\ge2$. [See the sums and the proof](THREE-TWOS.md) or [open the general theorem in Lean](lean/Three.lean).

To organise the cycles, look at the minimum number of high choices during the walk and whether they sit together. The written proofs give all cycle lengths and counts at three budgets.

| Twos when all choices are low | Families | Example |
| --- | ---: | --- |
| [Three](THREE-TWOS.md) | 3 | At seven pairs, 64 starts split into cycles of 8, 8, 10 and 38 turns. |
| [Four](FOUR-TWOS.md) | 5 | At eight pairs, the second pair alone returns in 59 turns. |
| [Five](FIVE-TWOS.md) | 7 | At ten pairs, 638 starts fit into 24 cycles. Their periods range from 3 to 73. |

Two [rotation rules](ROTATIONS.md) also work at larger budgets. The [multiset proof](MULTISETS.md) combines them by letting several marks share a position. For example, at twelve pairs and six twos it explains why 609 starts return in 29 turns. The [full count](ELIMINATION.md#all-2510-starts-at-twelve-pairs-and-six-twos) explains the other 1,901 starts too.

## Why do the counts go 3, 5, 7, 11, 15?

These are the numbers of ways to split three, four, five, six and seven into positive integers when order is ignored. For example, the three partitions of three are $3$, $2+1$ and $1+1+1$. They match the three kinds of walk with three twos once there are at least five pairs.

[![In eight visits two runs of two become a triple and a single. Both words have the same partition, 3 + 3 + 1.](figures/partition.svg)](PARTITIONS.md)

The [partition theorem](PARTITIONS.md) works at **any budget** $b$ with at least $2b-1$ pairs. Each cycle keeps the same partition. Every partition occurs. We can read it from a single word without following the cycle. The [Lean proof](lean/Probe.lean) verifies that each count used to read the partition survives every visit.

A partition can contain several cycles of different lengths. The [deletion rule](ELIMINATION.md#remove-one-layer) finds the repetition lengths that determine each period.

## The 15 extra edges

At `11000`, raising the third pair is blocked. In the Geometry atlas, the same label describes a product of two signs. Multiplying by the third sign gives `00011` because all five signs multiply to +1. The 15 extra edges from sign multiplication form the **Petersen graph**.

[![The Petersen graph. Position pair 12 connects to the three disjoint pairs 34, 35 and 45.](figures/petersen.svg)](https://polylabs-research.net/prime-geometry#boundary)

[Select a vertex on the site](https://polylabs-research.net/prime-geometry#boundary) to see the three neighbours of any pair.

## When pairs overlap

When consecutive pairs share a member, a piece can move more than once per turn. Put two pieces on a chain of *L* links, with *L* twos available when both pieces are at zero. Their site numbers *i* and *j* must satisfy 0 ≤ *i* ≤ *j* and *i* + *j* ≤ *L*.

Read *j* across and *i* upwards from zero. Marks with the same shape in a panel belong to the same cycle.

[![On a nine-link chain one cycle covers all 30 positions. At fifteen links the 72 positions split into cycles of lengths 22, 24 and 26.](figures/chains.svg)](https://polylabs-research.net/prime-geometry#chains)

At nine links, one cycle covers the whole triangle. Add a third piece with the same nine twos and the walk splits into seven cycles. The [two-piece criterion](THEORY.md#the-single-cycle-criterion) uses primes and doubling. The prime comes from the length of the chain. These results make no prediction about the distribution of twin primes.

## Reproduce the results

Run from the repository root with Python 3.10 or later. The scripts use only the standard library.

```sh
python3 check.py
python3 figures.py
python3 short_returns.py
python3 return_figure.py
python3 cycle_spectrum.py
python3 partitions.py
python3 visit_figure.py
python3 elimination_checks.py
python3 spacing_figure.py
```

The [verifier](check.py) compares direct exchanges with an independent path count on 77 grids covering 53,233 starts. It also checks chain lengths 1 through 64 and the three-piece example. The [original figure script](figures.py) regenerates the two-turn, Petersen and chain figures.

The [short-return checks](short_returns.py) compare the predictions with the published turn rule on 136 grids covering 1,114,095 starts. The [ring figure script](return_figure.py) draws the two-twos and partner-switch diagrams.

The [cycle checks](cycle_spectrum.py) compare the counts and periods with direct simulation for all **2,901,856 starts** at budgets three, four and five, up to 35 pairs. That covers 96 combinations of pair count and budget. The script also checks 19,474 returns for the two rotations and 93,655 for the multiset rule through 20 pairs. Some of these tests cover the same starts.

The [partition checks](partitions.py) cover 1,748,286 starts over 100 grids through 19 pairs. The [visit diagram script](visit_figure.py) draws the two visit rings, the five multiset steps and the partition example.

The [general checks](elimination_checks.py) compare the periods and cycle counts against the original turn for all 171 positive-budget grids through 18 pairs, covering 4,980,717 starts. [spacing_figure.py](spacing_figure.py) draws the two cases at 1,301. The optional [billion-turn check](ELIMINATION.md#reproduce-the-results) uses a C++17 compiler.

Run `python3 growth.py 73 6 --witness` to see the winning partition and one starting word. The [growth checks](growth_checks.py) compare the maximum with simulation, the full cycle census and the six-twos formulas.

Run `python3 winning_checks.py --example 26 19` to check the highlighted partition and print an infinite sequence of winning widths. The [full replay](ALL-WINNERS.md#replay) covers all 113,209 leading candidates.

The [staircase RH criterion](analytic/README.md) has a separate Mathlib build. With Lean installed through Elan, run the [original walk proofs](lean/README.md) from the repository root.

```sh
cd lean
lake build
```

The [guide to the proof](lean/README.md#the-general-counting-theorem) connects the recurrence to the original turn rule. Lean also checks both returns at 1,301 and seven complete finite cycle lists. The research notes await independent peer review.

## Source and licence

[Geometry atlas](https://polylabs-research.net/geometry-atlas) and [Primes](https://polylabs-research.net/primes) · PolyLabs Research · 16 December 2026. The [research note](https://polylabs-research.net/prime-geometry) has not undergone peer review.

[Apache 2.0](LICENSE) for code · [CC BY 4.0](LICENSE-CC-BY-4.0) for text and figures · [Attribution](NOTICE)
