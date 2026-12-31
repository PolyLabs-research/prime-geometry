# Does overlapping square geometry preserve the full period?

**No. At 26 twos, every neighbouring pair of centres overlaps. The
winning formula still loses a factor of three.** Even the candidate
that needs the extra factor shares a square position with every other
candidate individually.

The surprise is how local the failure looks. Of the three ways to
pick four consecutive centres, just one loses that factor. Sliding
the block one place restores the full period, even though the number
of shared positions at each step stays the same.

![Six groups at budget 26 form a chain. Centres 36 through 42 lose a factor of three. Centres 38 through 44 and 40 through 46 keep the full period.](figures/overlap.svg)

## Why the chain looks promising

Each [leading partition](QUASI.md) supplies a candidate for the
longest first return. In a budget $b=T_k+r$ with $T_k=k(k+1)/2$
and $0\le r\le k$, group the candidates by the total $V$ spent on
repeated parts. The group's centre is $C=k^2+2V$. A position $i$
is aligned if the offset there equals $C-i^2$.

The [square geometry theorem](CORE.md) gives each group precisely
the shared positions $[r-V,k-V]$. Moving to the next group slides
the interval one step. Neighbours overlap in $k-r$ positions.

At $26=21+5$ the height is 6. The six groups have centres
36, 38, 40, 42, 44 and 46. Their shared intervals run from
$[5,6]$ to $[0,1]$. In particular the chain is connected.

The partition responsible for the extra factor is

$$
8+5+4+3+2+1+1+1+1.
$$

Its offsets are $44,41,38,33,26,17,0$. Positions 1 through 5
follow $42-i^2$. This interval meets **all six** group intervals.
The shared index may differ between comparisons. It is the position
in the square pattern that agrees, after measuring from each centre.

## The missing condition is a win at one width

At a given width $n$, the smallest divisor wins, with ties settled
by the order of the numerator coefficients. Let $U$ be the combined
period of the divisors in the collection under consideration.
Full period means that the shortest repeat of the winning polynomial
is $U$. When we restrict the candidates, we recompute $U$ for that
collection.

Among all candidates at budget 26, the shift $U/3$ changes just one
divisor, and only at certain widths. In the [coefficient order](periods.py), starting
from zero, that candidate is 19. Among 36 candidates, it alone
needs a period of 243 for its 3-part. Its 3-part at residues
44, 125 and 206 modulo 243 is respectively 2,187, 729 and 729.
Other residue classes modulo 81 show no change under this shift.

**Single changing candidate criterion.** If only candidate $X$
can change divisor under a shift, that shift changes the winning
label somewhere exactly when $X$ wins at a cheaper endpoint of
some comparison. This follows from the [two-winner comparison](LOSSES.md#the-test-for-a-disappearing-factor).
All rivals have the same divisor on the two sides. The criterion
includes the coefficient order in a tie.

For a collection $S$ containing $X$ and at least one rival, measure

$$
M(S)=\max_{n\text{ on a cheaper side}}
          \min_{j\in S,\ j\ne X}\frac{d_j(n)}{d_X(n)}.
$$

The maximum exists because the divisors are periodic. Above 1 there
is a strict win. Below 1 there is always a strict defeat. At exactly
1 the tie rule matters. Adding rivals to the same cheaper-side test
can only decrease this maximum or leave it unchanged.

For the full budget 26 the best ratio is **$620/729$**. At a width
attaining it, the changing divisor is 11,664 and the best rival
has 9,920. Even the best choice of width leaves a smaller rival
divisor. This explains why the winning formula needs only $U/3$.

## The first failure along the chain

We checked all 21 nonempty consecutive blocks of the six centres.
Each single group, each adjacent pair and each consecutive triple
needs its entire combined period. All three four-centre blocks
contain candidate 19.

| Centres | Best rival-to-target ratio | Shortest period |
| :--- | ---: | ---: |
| 36, 38, 40, 42 | $620/729$ | $U/3$ |
| 38, 40, 42, 44 | $403/243$ | $U$ |
| 40, 42, 44, 46 | $2821/1458$ | $U$ |

Both blocks of five and the full set of six lose exactly a factor
of three. This gives four losses among 21 blocks. For each block
we also checked [minimality](PERIODS.md#a-short-check-of-minimality)
at every prime dividing the reported period.

## How much alignment can coexist with a hidden change?

Now allow **any subcollection** containing the changing candidate.
We ask specifically about its change from 729 to 2,187. For this
change to be hidden, how many consecutive aligned positions can
all members still have in common?

| Budget | Changing candidate | Rivals sufficient to hide the change | Common indices | Best ratio for these rivals |
| ---: | ---: | :--- | :--- | ---: |
| 26 | 19 | 0, 1, 9, 16, 24 | 2, 3 | $77/81$ |
| 27 | 41 | 0, 1, 8, 20 | 2, 3, 4, 5 | $217/243$ |

At 27 the expensive residue is 46 modulo 243 and the two cheaper
ones are 127 and 208. Again every other candidate is unchanged.
Each row gives a small example where every member shares the listed
positions. Any collection containing the target still has 243 as its
joint period at 3. Its one-third shift cycles the three lifts of each
residue modulo 81 in one direction or the other. Both cheap lifts
give the same vector of local divisors, so either suffices for the test.

Remove any one listed rival and a strict win becomes possible.
The best ratios against **all** the rivals are $620/729$ at 26 and
$1/9$ at 27.

**The lengths two and four are sharp for this change.** In each
example the changing candidate aligns precisely at positions 1 to 5.
For each possible longer run it suffices to consider all candidates
covering that run. A strict win against that entire collection works
unchanged against every subset that keeps the changing candidate.

| Budget | Required indices | Candidates covering them | Changing divisor at a witness | Smallest rival divisor |
| ---: | :--- | ---: | ---: | ---: |
| 26 | 1–3 | 16 | 2,916 | 18,972 |
| 26 | 2–4 | 20 | 2,916 | 13,860 |
| 26 | 3–5 | 16 | 2,916 | 14,964 |
| 27 | 1–5 | 7 | 11,664 | 86,800 |

Every longer run contains one of those intervals, so none can hide
this particular change. These restricted collections let us test
what overlap alone implies. The complete set of leading partitions
at a budget is a more specific problem.

## What remains open

Among the 105 nontriangular budgets through 120, the [initial survey](losses.csv)
and its [extension](losses-extension.csv) give the following split.

| Positions shared by neighbours | Count keeping full period | Budgets with shorter periods |
| ---: | ---: | :--- |
| 0 | 12 | 9 and 27 |
| 1 | 12 | 26 |
| At least 2 | 78 | None found |

A sharper question for **complete budgets** is whether $k-r\ge2$
guarantees the full period. This would leave just the final two
budgets of each triangular row to investigate. The calculation
here gives no proof of that implication. In particular, sharing
positions in a selected subcollection is a different condition from
overlap between every pair of neighbouring complete groups.

The [follow-up through 190](RANGE.md) checks 136 nontriangular budgets
with at least two positions of overlap and gives a written proof for
a wider interval at the start of sufficiently large rows.

## Reproduce the checks

The [optimiser](overlap.py) fixes the cheaper 3-part and forms one
vector of rival-to-target ratios per local residue at every other
prime. The two cheaper lifts have identical local values. The Chinese
remainder theorem makes choices at different primes independent.

Discard a vector if another at the same prime is at least as good in
every coordinate. This preserves the maximum. For the two small
examples, multiplying one remaining vector per prime gives only 384
and 432 products. For larger sets the search also bounds each ratio
by granting it its best remaining multiplier at every prime. If even
one rival cannot clear the best minimum already attained, the branch
can be skipped.

[Overlap.lean](lean/Overlap.lean) proves the single changing candidate
criterion and the intersection with every candidate at 26 in the
cost-list model. [OverlapBounds.lean](lean/OverlapBounds.lean) proves
the two upper bounds over the reduced tables in the kernel and shows
how bounds covering all cheaper endpoints imply a hidden shift.

The [Python checks](overlap_checks.py) establish the link between the
recurrence and those tables. They independently rebuild local periods
from the original column recurrence, compare the reduced vectors with
the Lean inputs, and check the witnesses. A separate strict-win search
rules out a better ratio for the full sets. The complete calculation
from partitions to periods is a finite computational proof with
selected steps formalised in Lean.

~~~sh
python3 overlap.py
python3 overlap_checks.py
python3 overlap_figure.py
cd lean
lake build
lake env leanchecker --fresh OverlapBounds
~~~
