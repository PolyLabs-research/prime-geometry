# Checking the staircase criterion

The [research note](../STAIRCASE-RH.md) explains the problem and what remains open.
This package proves equivalences with Mathlib's `RiemannHypothesis`.
Its definition of the staircase LCM comes directly from
[the original Lean package](../lean/Staircase.lean).

## Build

Use the pinned Lean 4.35.0 toolchain through Elan. From the repository root,
run the following in a shell with `lake` on its path.

```sh
cd analytic
lake exe cache get
lake build
```

On a fresh checkout Lake retrieves the exact dependency revisions recorded in
[lake-manifest.json](lake-manifest.json). The Mathlib cache saves time.
The analytic proofs build separately so that `cd lean && lake build`
still needs only the Lean toolchain.

## Audit the main results

On Linux with Bash, Python 3 and the pinned toolchain, run
`./verify.sh` inside this directory. This builds the package and exports
582 named results with their dependencies. It runs the bundled Nanoda,
con-ron and Lean checkers on that data file. Nanoda is configured to reject
axioms beyond `propext`, `Classical.choice` and `Quot.sound`.
The script requires space for a temporary proof export and deletes it when
it exits. It runs directly on locally trusted code. It does not isolate the
build or compare the statements with an external challenge.

To inspect the statements themselves, run `lake env lean Audit.lean`.
This also lists the axioms used by each endpoint. The code in
[Audit.lean](Audit.lean) is separate from the proof.

## Read the proof

The main results are in the namespace `PrimeGeometry.Layers`.

| File | Result |
| --- | --- |
| [StairDiv](StairDiv.lean) | A geometric description of common multiples. The distinct primes are exactly those through $2k-3$ at heights $k\ge3$. |
| [StairBalanced](StairBalanced.lean) | The exact divisibility criteria for every even exponent $2t$ and odd exponent $2t+1$ with $t\ge1$. |
| [StairError](StairError.lean) | `staircase_psi_error` bounds the difference from $\psi(k)+\psi(2k)$ by $6\log^2 k$. |
| [Dyadic](Dyadic.lean) | Recover the estimate on all indices from the sum at $k$ and $2k$ and a bound on one-step jumps. |
| [VonKoch](VonKoch.lean) | Pass between natural and real arguments. Invoke the two conditional analytic implications. |
| [StairCriterion](StairCriterion.lean) | `staircase_iff_RH` and `staircase_isBigO_iff_RH` give the versions with an unspecified constant. |
| [StairSmall](StairSmall.lean) | Direct integer certificates for heights 5 to 73, checked by `decide +kernel`. |
| [StairLarge](StairLarge.lean) | Bounds for heights 4 and 5 and a conditional bound from 74 onwards. |
| [StairSharp](StairSharp.lean) | `staircase_unit_iff_RH`, `staircase_start_iff` and `staircase_record_iff_RH` fix the cutoff and the record. |
| [StairSquares](StairSquares.lean) | `staircase_squares_iff_RH` follows from monotone interpolation between consecutive squares. |
| [StaircaseAnalysis](StaircaseAnalysis.lean) | `staircase_square_unit_iff_RH` gives the square-height statement with explicit constants. |

## Cancellation between strips

[The strip investigation](../STRIP-PAIRS.md) studies signed row changes.
The following unconditional results use no RH estimate.

| File | Result |
| --- | --- |
| [StripDefs](StripDefs.lean), [StripSigns](StripSigns.lean) | Strips 8 through 11 all have positive excess and their sum exceeds ten. |
| [StripLoss](StripLoss.lean) | Only the two endpoint corrections survive a sum over adjacent strips. |
| [AlternatingFloor](AlternatingFloor.lean), [AlternatingRows](AlternatingRows.lean) | An alternating sum on quotient heights selects exactly the row changes with odd quotients. |
| [AlternatingBound](AlternatingBound.lean) | At most twice the integer square root of the height times the maximum sample size is needed to bound an alternating sum. |
| [AlternatingPsi](AlternatingPsi.lean), [AlternatingLinear](AlternatingLinear.lean) | Control the prime-power sums and the straight line separately. |
| [AltStair](AltStair.lean), [StairCancellation](StairCancellation.lean) | The selected rows have total signed change of order at most $\sqrt N\log^2 N$. |
| [PairedBands](PairedBands.lean), [PairDensity](PairDensity.lean) | The remaining signed differences compare adjacent bands. Their row density tends to $1-\pi/4$. |

[StripCriterion](StripCriterion.lean) proves the exact split and the equivalence
at square heights. [PairTail](PairTail.lean) proves a bound for the omitted
pairs and `shortPairs_iff_RH`. [PairMoment](PairMoment.lean) gives two
sufficient conditions. Neither condition is asserted unconditionally.

From the repository root run `python3 strip_checks.py` for the finite
interval tests or `python3 strip_figure.py` for the plot. These Python
scripts are independent of the formal proofs.

## Early blocks and prime sums

[The research note](../DYADIC-MOMENTS.md) distinguishes the signed
criteria from the sufficient estimates on weighted squares. All results
below use the same square height $N=m^2$.

| File | Result |
| --- | --- |
| [StairJump](StairJump.lean) | The ratio $R_k/R_{k-1}$ divides $(2k)(2k-3)$ for $k\ge2$. |
| [BandWidth](BandWidth.lean) | The width of both intervals, including rounding, is at most $m^2/(5r^2)$. |
| [MomentDyadic](MomentDyadic.lean) | The weighted second moment splits into dyadic blocks. A common $O(m^2\log^2 m)$ bound on those blocks would suffice for RH. |
| [MomentEdge](MomentEdge.lean) | Bounds on the absolute sum and weighted second moment over any subset of the tail. The block estimate holds for $R\ge m/(4\sqrt{\log m})$. |
| [MomentCut](MomentCut.lean) | `earlyPairs_iff_RH` keeps just the pairs satisfying $r\log^2m<m$. Signed, absolute or second moment estimates per early block would each suffice. |
| [PrimeGap](PrimeGap.lean), [GapVariation](GapVariation.lean) | Higher prime powers give a monotone contribution bounded by a constant times the square root of the height. Disjoint intervals allow a single variation bound. |
| [LossVariation](LossVariation.lean) | Each pair of intervals costs at most $96\log^2m$ in the LCM correction. |
| [PrimeBlocks](PrimeBlocks.lean) | `prime_block_error` gives a weighted square error of $O(m^2)$ per early block. `prime_blocks_iff` transfers the proposed bound in both directions. |
| [PrimeSigned](PrimeSigned.lean) | The total absolute error in replacing the retained pairs by prime sums is $O(m)$. `earlyPrimePairs_iff_RH` proves the prime version of the signed criterion. |

[Reproduce the separate numerical scan and figure](../DYADIC-MOMENTS.md#reproduce-the-results).

## Testing the first pair

[The first-pair note](../FIRST-PAIR.md) gives the interval formula, a
worked example, diagrams and a separate numerical experiment. Start
with [FirstIntervals](FirstIntervals.lean) for the prime-sum statement.

| Files | Result |
| --- | --- |
| [FirstWeights](FirstWeights.lean), [FirstInverse](FirstInverse.lean) | The comparison with coefficients $3,-2,-1$ controls the full error under a linear growth assumption. |
| [FirstSample](FirstSample.lean) | For logarithmic steps, sampling at square heights or multiples of four preserves the estimate. |
| [FirstTheta](FirstTheta.lean), [FirstPair](FirstPair.lean) | The reweighted square comparison is equivalent to RH for the LCM, two prime sums and a single prime sum. |
| [FirstIntervals](FirstIntervals.lean) | Two adjacent intervals give the main term $m^2/60$. The rounding correction ranges from $-3/4$ to $29/15$, with both endpoints attained. |
| [FirstAngles](FirstAngles.lean), [FirstRoot](FirstRoot.lean) | Rational inequalities and continuity give a complex exponent with real part strictly between $1/2$ and 1 for which the original comparison vanishes before rounding. |
| [FirstWave](FirstWave.lean), [FirstObstruction](FirstObstruction.lean), [FirstSeparation](FirstSeparation.lean) | On a strictly increasing comparison curve the equal-weight readings can stay bounded at every integer height while the weighted square-height estimate fails. |
| [FirstAltTheta](FirstAltTheta.lean), [FirstDilation](FirstDilation.lean) | For both weights the alternating sum over reciprocal scales is $O(m)$ for one prime sum and $O(m\log m)$ for two. |

## Isolating the first comparison

[The overlap note](../INTERVAL-OVERLAP.md) gives the calculation and examples.
Start with [OverlapCore](OverlapCore.lean) for the final statement. The proof
of recovery is unconditional. The bound on the signed sum is equivalent to RH.

| Files | Result |
| --- | --- |
| [OverlapMask](OverlapMask.lean), [OverlapRows](OverlapRows.lean) | Combine alternating signs into weights of least period 120. Separate the first comparison from all rows at or below $N/6$. |
| [OverlapDeep](OverlapDeep.lean), [OverlapFilter](OverlapFilter.lean) | Three heights give weights of least period 720. The first comparison and the signed sum on rows through $N/12$ add to $O(\sqrt N+1)$. |
| [OverlapAbsolute](OverlapAbsolute.lean), [OverlapCriterion](OverlapCriterion.lean) | The signed criterion is equivalent to RH. Taking absolute values row by row costs at least $N/60$ at $N=(60t)^2$ for positive integers $t$. |
| [OverlapWindow](OverlapWindow.lean) | Remove rows through $m$ at cost $O(m)$ for the three-height sum. |
| [OverlapDepth](OverlapDepth.lean), [OverlapGrowing](OverlapGrowing.lean) | Removing denominators 2 through $K$ costs at most a factor $K^2$. Take $K=5L-1$ with $L=1+\lfloor\log m\rfloor$. |
| [OverlapExpansion](OverlapExpansion.lean), [OverlapWeight](OverlapWeight.lean) | Express weighted comparisons in rows. Each resulting weight has absolute value at most $3K^2$. |
| [OverlapSupport](OverlapSupport.lean), [OverlapCore](OverlapCore.lean) | Restrict to $m<j\le m^2/(15L)$. Each row belongs to at least $2L$ original copies. The signed criterion on these rows is equivalent to RH. |

## Comparing neighbouring bands

[The neighbouring-band note](../NEIGHBOURS.md) explains the identity, the
threshold for discarding group averages and the finite experiments.

| Files | Result |
| --- | --- |
| [NeighbourBands](NeighbourBands.lean), [NeighbourDefs](NeighbourDefs.lean) | Convert the retained rows to quotient bands. Define each density using the exact integer length. |
| [NeighbourDensity](NeighbourDensity.lean), [NeighbourAverage](NeighbourAverage.lean) | Resolve the signed group total into neighbouring density changes and one term for the group average. |
| [NeighbourMask](NeighbourMask.lean) | The stretched basic weights have sharp discrepancy $11r$. The combined weights have discrepancy at most $11K^3$. |
| [NeighbourAbel](NeighbourAbel.lean), [NeighbourDrift](NeighbourDrift.lean) | Control the signed integer lengths by summation by parts and an explicit rounding bound. |
| [NeighbourBlocks](NeighbourBlocks.lean) | The sum of absolute costs of removing averages for $Q^2\ge Km$ is at most $53K^2 m$. |
| [NeighbourCriterion](NeighbourCriterion.lean) | The last incomplete group costs at most $18K^2 m$. The signed test on complete groups is equivalent to RH. |
| [NeighbourLocal](NeighbourLocal.lean), [NeighbourTarget](NeighbourTarget.lean) | A uniform $C m\log m$ bound on individual readings at the visited starts would imply RH. This estimate remains open. |

## Pairing consecutive stretches

The [stretch note](../STRETCHES.md) separates the general inequalities from
the finite tests. No numerical estimate from the scan is assumed as an axiom.

| Files | Result |
| --- | --- |
| [StretchDefs](StretchDefs.lean), [StretchDual](StretchDual.lean) | Label constant-sign stretches of the centred prefix. The sum of absolute subtotals is the largest reading attainable by choosing a sign per stretch. |
| [StretchAbel](StretchAbel.lean), [StretchBound](StretchBound.lean) | Such sign choices never increase an absolute step of the prefix. Bound the combined cost by deviations from any reference density. |
| [StretchSharp](StretchSharp.lean) | Artificial densities chosen from $0,2$ attain equality for every prefix with zero endpoints. |
| [StretchPairs](StretchPairs.lean) | Grouping subtotals keeps their cost between the absolute signed total and the sum of absolute subtotals. Pair adjacent nonzero-prefix stretches in order. |
| [StretchCriterion](StretchCriterion.lean) | Either a uniform $C m\log m$ bound per complete group or a $C m\log^2 m$ bound on their summed costs implies RH. The latter also suffices with stretches counted separately. All three estimates are open. |

## Bounding the combined cost without pairing

The [combined bound note](../COMBINED.md) explains the cutoff and the
remaining open estimate. The suffix bound and the rowwise obstruction
are unconditional.

| Files | Result |
| --- | --- |
| [CombinedWeight](CombinedWeight.lean) | Möbius inversion gives the exact doubling recurrence for the removal coefficients. Their absolute sum $W$ is bounded by $K$ times its binary length. |
| [CombinedGroup](CombinedGroup.lean) | Charge each late group to its prime logarithms. A common estimate for early and late groups uses the same exact row endpoints. |
| [CombinedSplit](CombinedSplit.lean), [CombinedTail](CombinedTail.lean) | The unpaired cost of all complete groups with $QK^2\ge mW$ is at most $15mK^2$. |
| [CombinedCore](CombinedCore.lean) | The retained cost bound is equivalent to the full unpaired bound. The signed bound on the retained groups is equivalent to RH. |
| [CombinedFirst](CombinedFirst.lean), [CombinedRows](CombinedRows.lean) | Compute the first coefficient at binary levels. Bound the cost from below if every integer row is charged separately. |
| [CombinedLevel](CombinedLevel.lean), [CombinedBarrier](CombinedBarrier.lean) | For any constant, the first band alone violates the rowwise bound at arbitrarily large retained heights. |

## Moving early groups to smaller rows

The [smaller rows note](../SHIFT.md) gives the construction and worked
examples. The error of the move has a vanishing ratio to $m(\log m)^2$.
Both bounds on the new readings remain open.

| Files | Result |
| --- | --- |
| [ShiftDefs](ShiftDefs.lean), [ShiftIdentity](ShiftIdentity.lean) | Freeze the weights, commute alternation through the bands and identify the exact error of removing the first copies. |
| [ShiftCost](ShiftCost.lean), [ShiftMass](ShiftMass.lean) | The reciprocal sum of absolute removal weights is at most $3(1+\log K)^2$. Count multiples to bound the absolute depth weights. |
| [ShiftWidth](ShiftWidth.lean), [ShiftAlt](ShiftAlt.lean) | Telescope the two pieces per denominator. Apply the alternating prime error bound to obtain the price at any positive depth. |
| [ShiftBound](ShiftBound.lean), [ShiftScale](ShiftScale.lean), [ShiftCore](ShiftCore.lean) | Choose the depth separately in each group and sum the absolute errors with a logarithmic saving. |
| [ShiftLimit](ShiftLimit.lean) | The normalized total price tends to zero. Eventually the upper row endpoint falls by at least a factor of $4L^2$. |
| [ShiftWindow](ShiftWindow.lean) | Reconstruct both totals from any error table agreeing with the actual one through $\lfloor m^2/P\rfloor$, where $P=\min(K^3,\lfloor\sqrt{Km}\rfloor)$. |
| [ShiftCriterion](ShiftCriterion.lean) | The relocated unpaired bound is equivalent to the full unpaired bound and implies RH. The relocated signed bound is equivalent to RH. |
| [ShiftRows](ShiftRows.lean) | Give each row one signed coefficient by combining all copies of that row. |
| [ShiftFirst](ShiftFirst.lean), [ShiftLevel](ShiftLevel.lean) | The first nonzero copy after depth $R$ occurs by $2R$. The first group is retained and moved at arbitrarily large binary levels. |
| [ShiftBarrier](ShiftBarrier.lean) | Charging the combined rows separately still violates every uniform bound on the target scale. |

## Before the second copy arrives

[The first interval](../FRONT.md) examines the top of the shifted first
group. The proof uses an elementary prime counting estimate and the
alternating error bound. The independent estimate of the signed sum
is open.

| Files | Result |
| --- | --- |
| [FrontSum](FrontSum.lean), [FrontSieve](FrontSieve.lean) | Count multiples of prime squares to guarantee two squarefree indices in a short interval. |
| [FrontRange](FrontRange.lean), [FrontPair](FrontPair.lean) | The sieve applies eventually. The squarefree witnesses bound the first two surviving denominators. |
| [FrontBand](FrontBand.lean), [FrontInterval](FrontInterval.lean) | When $Q(e-d)\le d$, every row before the second copy enters has the same coefficient. This condition holds for all sufficiently large heights in the first group. |
| [FrontWeight](FrontWeight.lean), [FrontParity](FrontParity.lean) | Compute the removal coefficients from the odd parts. The front vanishes when the spacing condition holds and $5\mid L$. The cubic depth is always even. |
| [FrontCopies](FrontCopies.lean) | Split off the whole interval, move it below the second endpoint and identify the exact remainder. |
| [FrontPrice](FrontPrice.lean), [FrontBound](FrontBound.lean) | Bound the price of that move by $O(m(\log m)^2/\sqrt L)$. The new first group reading uses only rows through $\lfloor m^2/(Qe)\rfloor$. |

## Reversal of the relocated first group

The [combined reading](../MIX.md) keeps the rows through $V=\lfloor m^2/(Qe)\rfloor$ fixed and translates the quotient argument of the weights. The proof of reversal works for any input function. The bound on the first group uses the prime error and the earlier relocation theorem.

| Files | Result |
|---|---|
| [MixDefs](MixDefs.lean), [MixOld](MixOld.lean), [MixNew](MixNew.lean) | Compute both coefficients as sums of differences between the parities of two integer quotients. |
| [MixRows](MixRows.lean) | Combine them on each row and sum over quotient bands. |
| [MixBalance](MixBalance.lean), [MixCost](MixCost.lean) | Bound the sum of the combined weights over any consecutive quotient interval independently of its length. |
| [MixMean](MixMean.lean), [MixKernel](MixKernel.lean) | Average over the subset sums of widths $1,\ldots,2QR$. This same average kills every row and hence every translated reading. |
| [MixSpread](MixSpread.lean), [MixTranslate](MixTranslate.lean) | A nonzero initial value must reverse sign by $QR(2QR+1)$. The first reversal controls its magnitude. |
| [MixBoundary](MixBoundary.lean) | Express the signed change exactly using the prime intervals crossing each boundary. Bound the shifted first group by the magnitude of that change at the first reversal plus the relocation cost. |

The uniform bound for the signed boundary sum remains open. The numerical examples are separate from the proof.

## Uniform estimates on the way to a reversal

The [boundary study](../REVERSAL.md) measures how much the combined sum changes in one step and how much those changes can accumulate.

| Files | Result |
|---|---|
| [ReversalJump](ReversalJump.lean) | The change at a reversal equals the starting magnitude plus the overshoot. The last step reads one band at each boundary. |
| [ReversalSlope](ReversalSlope.lean), [ReversalPack](ReversalPack.lean) | Compare equal integer quotient drops with a decreasing rational function. Pack runs of equal drops using the gaps between runs. |
| [ReversalCount](ReversalCount.lean) | When $u^5\le m$, at most $21m(1+\log u)/u$ rows through $m$ hit any given quotient residue modulo $u$. |
| [ReversalMass](ReversalMass.lean) | Combine the contributions of all dilated signs using two harmonic sums and the clipped interval bound. |
| [ReversalScale](ReversalScale.lean), [ReversalTail](ReversalTail.lean) | For any single shift the absolute row cost through $m$ is $O(m(\log m)^2/\sqrt K)$, uniformly in the offset. |
| [ReversalBound](ReversalBound.lean), [ReversalWide](ReversalWide.lean) | Isolate the upper bands. Disjoint blocks of consecutive bands give a second residue count for rows above $m$. |
| [ReversalWindow](ReversalWindow.lean) | Extend the cutoff to $\lfloor m^2/b\rfloor$ for $4QR\le b\le m$. The accumulated estimate pays for each step. The overshoot estimate needs just the last one. |

## Pairing the larger rows

The [larger-row study](../UPPER.md) starts with the widest quotient bands and pairs consecutive hits at each width.

| Files | Result |
|---|---|
| [UpperTerms](UpperTerms.lean), [UpperPairs](UpperPairs.lean) | Express each alternating sum as complete differences and a possible unmatched hit at the narrow end. |
| [UpperEdge](UpperEdge.lean) | If $2u\le m$, the remaining band has at most five rows. |
| [UpperFold](UpperFold.lean) | Cancel full periods of shifts. Keep a single interval inside offsets $1,\ldots,u$ for any waiting time. |
| [UpperForm](UpperForm.lean), [UpperControl](UpperControl.lean) | Combine widths and give explicit bounds for the unmatched hits in one jump or a whole change. |
| [UpperSaving](UpperSaving.lean) | With $U=2QR$, the total error from the unmatched hits is $O(m(\log m)^2/(U^3\sqrt K))$ uniformly in the offset. Add the smaller-row estimate to recover the original reading. |
| [UpperSpan](UpperSpan.lean) | An interval bound at each width suffices to control the pairs in all runs. The worst intervals are expensive in both scans. |
| [UpperWeights](UpperWeights.lean) | Merge equal widths and use only the interval selected by the common offset at each width. |

The bound for the remaining paired sum is conditional. The estimates for the unmatched hits use no assumption on cancellation between primes.

## Cancellation across widths

The [common-shift study](../COMMON.md) separates pointwise bounds from identities under a finite average.

| Files | Result |
|---|---|
| [CommonBlocks](CommonBlocks.lean), [CommonBound](CommonBound.lean) | Keep contributions signed within a group of widths. Bound the paired part at a given offset and the full change at a first reversal. |
| [CommonRun](CommonRun.lean), [CommonFull](CommonFull.lean) | Changing the start by one width negates its contribution for any fixed length. The full contributions sum to the change of the original reading. |
| [CommonParity](CommonParity.lean), [CommonMean](CommonMean.lean) | For different exponents of two, one common shift at most the product of the widths negates the cross term. A single finite average gives the sum of class squares. |
| [CommonEnergy](CommonEnergy.lean) | Under that average the mean squared class cost is at most $1+\lfloor\log_2 U\rfloor$ times the mean signed square, for the pairs or for all rows. |
| [CommonHalf](CommonHalf.lean), [CommonRows](CommonRows.lean) | The sum of changes over one half-period per width is $-2T(0)$. Each is a single signed parity sum over rows. |
| [CommonCentre](CommonCentre.lean) | Average the class squares over common lengths. Bound the original first shifted group by the half-period class cost divided by two plus an arbitrarily small relocation error. |

The half-period formula removes the waiting time. A uniform bound for its class totals remains open.

## What a bound on the class totals requires

The [endpoint test](../CLASS.md) concerns the first shifted group. Its cost is the sum of the absolute values of the signed half-period totals, with one total for each exponent of two. The equivalence below is unconditional. The estimates on the sampled theta errors remain open.

| Files | Result |
|---|---|
| [ClassCut](ClassCut.lean), [ClassQuotient](ClassQuotient.lean) | Split each half-period into a complete alternating sum and endpoint terms. Expand the latter at the exact quotient denominators. |
| [ClassMass](ClassMass.lean), [ClassScale](ClassScale.lean) | The complete alternating sums together cost $o(m\log^2 m)$ even when charged separately. |
| [ClassBound](ClassBound.lean) | The difference between the two grouped costs is negligible. Boundedness on the target scale is equivalent for the original and endpoint costs. |
| [ClassPower](ClassPower.lean), [ClassSingle](ClassSingle.lean) | Compute the surviving coefficient of a power of two and bound its absolute contribution by the endpoint cost when it occupies a class alone. |
| [ClassFamily](ClassFamily.lean), [ClassHeights](ClassHeights.lean), [ClassTest](ClassTest.lean) | At arbitrarily large levels $L=3s$ with $s$ a power of two, the isolated width $4096s^3$ has coefficient $768s^3$. Bounded class costs imply $\lvert\theta(V)-V\rvert\log m=O(m)$ on these levels. |
| [ClassRoot](ClassRoot.lean), [ClassSufficient](ClassSufficient.lean) | Sum the inverse square roots of the quotient denominators. Give an explicit sufficient estimate on the theta errors for denominators from $Q$ to $Qe$. |

## Repeated endpoints

[Combining repeated denominators](../REPEAT.md) gives one matrix entry per class and endpoint. The formal results cover the exact algebra, the finite extremal test and the alternating sign calculation. The [asymptotic estimates](../REPEAT-BOUNDS.md), including the Mertens function argument, are paper proofs.

| Files | Result |
|---|---|
| [RepeatGroup](RepeatGroup.lean) | Reindex each quotient sum by its denominator, with a separate coefficient for the common endpoint. |
| [RepeatFront](RepeatFront.lean) | Use the first surviving correction to extend the divisor sum for every interior endpoint. |
| [RepeatOdd](RepeatOdd.lean), [RepeatSign](RepeatSign.lean) | Fixing the power of two leaves an odd divisor sum. Evaluate it with its exact quotient sign. |
| [RepeatSparse](RepeatSparse.lean) | Evaluate each band contribution. Every interior denominator outside the doubling sequences has coefficient zero in every class. |
| [RepeatCost](RepeatCost.lean) | Recover the common coefficient by conservation, express the original endpoint cost through the matrix and prove the dual test for arbitrary finite matrices. |
| [RepeatWitness](RepeatWitness.lean) | Alternating class signs detect at least a quarter of the absolute weight on the classes from a single doubling sequence at a given positive depth. |

## Nested intervals and a conditional implication to RH

[The nested calculation](../NEST.md) keeps the signed contribution from each interval between successive samples. [One selected class](../NEST-CONVERSE.md) retains its entire endpoint value at every sufficiently large height even when the earlier depths are discarded.

| Files | Result |
|---|---|
| [NestChain](NestChain.lean), [NestShell](NestShell.lean), [NestMass](NestMass.lean) | Reindex by doublings, telescope to shells, identify the missing coefficient and compute the signed and absolute sums of weights. |
| [NestBand](NestBand.lean), [NestCost](NestCost.lean) | Recover the common value with the raw class totals. Group the signed shells by starting valuation and depth. |
| [NestBlock](NestBlock.lean), [NestTerminal](NestTerminal.lean) | Bound sums using a reference per block. Keep the deepest contributions together and bound the rest by a geometric sum. |
| [NestShift](NestShift.lean), [NestPowers](NestPowers.lean) | The full endpoint cost changes by $o(m\log^2 m)$ on replacing $\theta$ by $\psi$. Both uniform bounds are equivalent. |
| [NestLCM](NestLCM.lean) | Each shell uses an exact squarefree LCM quotient. Only 2 and 3 can occur in adjacent quotients on the same chain. |
| [NestSelect](NestSelect.lean), [NestIsolate](NestIsolate.lean) | Select the jump and the largest row power. Compute the reading in its class exactly and show that every shallower shell contributes zero there. |
| [NestHeight](NestHeight.lean), [NestCross](NestCross.lean) | Prove eventual monotonicity of the denominators. Bound the overshoot at the first crossing and use a running maximum to recover every integer. |
| [NestConverse](NestConverse.lean) | `nest_one_iff` identifies the selected reading with a global $O(\sqrt{n\log n})$ error bound. `nest_class_RH`, `nest_psi_RH` and `nest_terminal_RH` give three conditional routes to RH. |
| [NestSharp](NestSharp.lean) | `nest_comparison_iff_RH` proves that $\lvert 2E(y)-E(V)\rvert=O(m\sqrt{\log m})$ for the selected endpoints is equivalent to Mathlib's RH. |

The uniform estimates on the actual prime errors remain open. The [block estimates](../NEST-BOUNDS.md) and [artificial example](../NEST-OBSTRUCTION.md) are paper arguments. The numerical data and figures are separate from the formal proofs.

## Bounding the surviving comparison directly

The [direct calculation](../DIRECT.md) separates the complete blocks from the signed sum that remains. In the notation of that note, the following results hold.

| File | Result |
|---|---|
| [DirectHarm](DirectHarm.lean) | Bound each centred factorial and harmonic sum by $1+\log n$, keeping the real quotient. |
| [DirectInvert](DirectInvert.lean) | Truncate Möbius inversion on the lattice of products for an arbitrary real-valued function. |
| [DirectQuot](DirectQuot.lean) | Identify the block exactly, isolate the tail and bound the sum of the comparison and the signed tail by $3D(1+\log y)+C\sqrt y+2$. |
| [DirectBound](DirectBound.lean) | Choose $D=\lceil m/\sqrt{\log m}\rceil$. Prove the cost is $O(m\sqrt{\log m})$ and bound the last remaining prime-power argument by $m/(\log m)^{5/2}$ eventually. |
| [DirectCriterion](DirectCriterion.lean) | `direct_rows` exchanges the order of summation. `direct_tail_iff` and `direct_iff_RH` prove the equivalences with the selected comparison and with Mathlib's RH. |

The signed tail estimate itself remains open. The obstruction to taking termwise magnitudes, the [two runs of levels](../DIRECT-LEVELS.md) and the [argument using only logarithmic windows](../DIRECT-WINDOW.md) are paper proofs outside the Lean export.

## Subtracting the area and keeping the odd rows

[The row calculation](../ROWS.md) uses two spacings to match the slope and logarithmic moment of the divisor weights. The signed sum over the remaining odd prime powers is still an open estimate.

| File | Result |
|---|---|
| [RowMoment](RowMoment.lean) | Bound the two moments and approximate the reciprocal sum to within $D$ using a harmonic estimate at real arguments. |
| [RowBlocks](RowBlocks.lean) | Bound the cumulative rounding error and evaluate the prime-power sum of a complete family of multiples by a factorial logarithm. |
| [RowCentre](RowCentre.lean) | Choose the coefficients at $h=D+1$ and $2h$. Prove both cancellations, the exact identity and the uniform bound $33h$ on the new weight. |
| [RowCost](RowCost.lean) | Match the area with the two factorials to within $131h(1+\log n)$ and bound the initial interval of rows. |
| [RowEven](RowEven.lean) | Sum the even prime powers. `row_pairs_bound` bounds the total saving of any disjoint adjacent pairs. |
| [RowOdd](RowOdd.lean) | Remove the initial interval and all even rows together with an explicit error. |
| [RowCriterion](RowCriterion.lean) | `row_reading_cost` pays for both endpoints and `row_odd_iff_RH` proves the new equivalence. |
| [RowStrip](RowStrip.lean) | Compute changes in the last strip by summing Möbius values. Bound how much a group can save when the readings vary within a known range. |

The lower bounds on the sum of magnitudes for [literal area strips](../ROW-OBSTRUCTION.md) and [corrected rows](../ROW-CORRECTED.md) are paper arguments. The formal group estimates provide finite inequalities used in those arguments. The export does not assert a lower bound on the signed sum.

## Combining shared divisors across strips

[The doubling argument](../FOLD.md) bounds the sum on multiples of any integer greater than one and gives a test where both axes are odd.

| File | Result |
|---|---|
| [SharedStrip](SharedStrip.lean) | Classify the second strip exactly. Express the coefficient of $p^a r$ for $a\ge1$ and $p\nmid r$ using only divisors of $r$ between $D/p$ and $D$. |
| [FoldMultiple](FoldMultiple.lean) | `fold_multiple_exact` collects all multiples of $q>1$ by least common multiples. `fold_multiple_bound` pays at most $D(1+\log n)$ for their total. |
| [FoldSieve](FoldSieve.lean) | Bound the cost of excluding any finite set of progressions. Count just the eligible squarefree divisors or use a reduced cutoff. |
| [FoldMoment](FoldMoment.lean) | Bound the odd-column prefix, slope, reciprocal sum, area and logarithmic moment. |
| [FoldSpacing](FoldSpacing.lean) | Subtract the count at spacing $2d$ from that at $d$ to retain odd multiples. Match the odd slope and logarithmic term at $H$ and $3H$. |
| [FoldColumns](FoldColumns.lean), [FoldCentre](FoldCentre.lean) | Remove the even columns, exchange the two axes, bound the new weight and compute the exact factorial correction. |
| [FoldCost](FoldCost.lean) | Pay for those changes, the early rows and all even rows with a single explicit estimate. |
| [FoldCriterion](FoldCriterion.lean) | `fold_odd_iff_RH` proves the criterion with both axes odd. `fold_sieved_iff_RH` allows a height-dependent list of exclusions and cutoff under the stated budget. |
| [FoldJumps](FoldJumps.lean) | Prove the corrected weight never changes at even positions and give its formula on the first two strips. |

[The comparison with termwise magnitudes and the density estimates](../FOLD-SIEVE.md) are paper arguments. The numerical tables are separate from the formal proofs.

## Analytic inputs and scope

[Mathlib](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679)
supplies the Chebyshev functions, the LCM identity and the definition of RH.
[SchoenfeldRH](https://github.com/AndrewVSutherland/schoenfeld-rh-lean/tree/7c447f133be3fe12fde0f6129565858d851da0a2)
supplies the bound under RH and the converse from
[rh-prime-error](https://github.com/AIOvernight/rh-prime-error/tree/c55887da891944dc9f9cc42de53b2216744e746b).
See [the upstream provenance record](https://github.com/AndrewVSutherland/schoenfeld-rh-lean/blob/7c447f133be3fe12fde0f6129565858d851da0a2/PROVENANCE.md).
These are dependencies, with no copy of the upstream source in this repository.

The arithmetic results up to and including [StairError](StairError.lean)
do not depend on SchoenfeldRH. The square-difference LCM is the object of
the criterion. The general shortest-period interpretation for walks in
[PERIODS.md](../PERIODS.md) is a separate assertion.
