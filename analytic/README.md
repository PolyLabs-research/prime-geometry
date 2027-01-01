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
28 named results with their dependencies. It runs the bundled Nanoda,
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
