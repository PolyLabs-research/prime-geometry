# Why does moving one high choice halve the wait?

Write 1,301 as the sum of thirteen primes.

$$
11+\mathbf{19}+\mathbf{29}+41+61+73+101+107+139+151+179+193+197.
$$

Replace $19+29$ with $17+31$. The sum stays the same. Use the same
pairs and the same visit order. Why does the first return change from
**94 turns to 47**?

![Two starts at 1,301. Raising pair 2 gives extra marks at positions 1 and 5 on a six-place ring. Raising pair 3 puts the marks at 2 and 5, giving half-turn symmetry.](figures/spacing.svg)

Both walks have [partition](PARTITIONS.md) $2+2+1+1$. The change puts
two marks exactly opposite one another. The pattern now repeats after
three steps round the ring instead of six. Those marks describe where
to put pairs of bits back into a shorter walk.

**Result.** For any $n\ge1$ disjoint pairs and $0\le b\le n$ twos,
we can calculate a word's first return, and the number of cycles of
each length, without listing all legal words. For a cycle with a
blocked visit, the partition and **one repetition length per column**
suffice to give the period. If no visit is ever blocked, the return
takes two turns.

The [complete proof of the reduction](STREAMS.md) gives the inverse
construction and proves that it counts every cycle exactly once.
The [Lean theorem](lean/Spectrum.lean) proves the turn counts directly
from the exchange rule. This note explains the calculation, the
exceptional case and the checks. [Python implementation](elimination.py)
· [Guide to the formal proof](lean/README.md#the-general-counting-theorem)

## The walk at 1,301

Use these lower primes in order, pairing each with the prime two above it.

$$
11,\ 17,\ 29,\ 41,\ 59,\ 71,\ 101,\ 107,\ 137,\ 149,\ 179,\ 191,\ 197.
$$

Their sum is 1,289, leaving six twos. Write 0 for low and 1 for high.
Visiting a 1 lowers it and releases a two. Visiting a 0 raises it if a
two is free. Otherwise it stays low and the visit is **blocked**.
A turn visits each pair once in order. In the two starts above all six
twos are already spent, so the very first zero is blocked.

### Remove one layer

Write the bits in visit order. Append a zero. Delete every adjacent
10 **simultaneously**, leaving any new 10s for the next pass.
Parentheses show which bits disappear.

| Start | With the extra zero and deletions marked | Remaining word |
| --- | --- | --- |
| 0100110011010 | 0(10)01(10)01(10)(10)0 | 001010 |
| 0010110011010 | 00(10)1(10)01(10)(10)0 | 001010 |

The remaining word has six bits. Consider the six gaps **after** them,
using a zero beyond the end as the last gap's right neighbour.
To restore the old word, count how many 10s were removed in each gap.
Whenever the neighbours are 1 and 0, **one insertion was mandatory**,
or those neighbours themselves would have disappeared. Here that
happens in gaps 3 and 5. Set those two insertions aside.

| Quantity | Pair 2 high | Pair 3 high |
| --- | --- | --- |
| All insertions | 1 0 1 0 2 0 | 0 1 1 0 2 0 |
| Mandatory | 0 0 1 0 1 0 | 0 0 1 0 1 0 |
| Extras | **1 0 0 0 1 0** | **0 1 0 0 1 0** |
| Shortest repeating block | 6 positions | 3 positions |

For the second pass both words give 00(10)(10)0. The result is 000,
with extra counts 0, 2, 0 and repetition length three. There are no
ones left. We removed four pairs, then two. These are the column
heights 4 and 2, giving row lengths 2, 2, 1, 1.

### Build the period back up

Follow **visits** by moving the updated front bit to the back of the
queue. Let $L$ be the least number of visits to restore a shorter
queue, and $R$ the number of times a 1 is immediately followed by a
0 in one period of the bits it visits, including across the join.
For the all-zero queue start at $L=1,R=0$.

At a layer of width $h$ with $M$ extras and repetition length $d$,
the walk and the extra pattern first reset together after $P$ shorter
visits. In that time we insert $I$ pairs, each adding two visits.

$$
P=\operatorname{lcm}(L,d),\qquad
I=\frac{P}{L}R+\frac{PM}{h},\qquad
(L,R)\longleftarrow(P+2I,I).
$$

The first contribution to $I$ counts mandatory pairs. The second counts
extras. The [proof](STREAMS.md#least-periods-and-multiplicities) shows
why every return must reset both pieces.

| Layer restored | Incoming $(L,R)$ | $(h,M,d)$ | $P$ | $I$ | New $(L,R)$ |
| --- | --- | --- | ---: | ---: | --- |
| Common inner layer | $(1,0)$ | $(3,2,3)$ | 3 | 2 | $(7,2)$ |
| Outer layer with pair 2 high | $(7,2)$ | $(6,2,6)$ | 42 | $12+14$ | $(94,26)$ |
| Outer layer with pair 3 high | $(7,2)$ | $(6,2,3)$ | 21 | $6+7$ | $(47,13)$ |

A complete turn moves $n$ places on a visit cycle, so it splits that
cycle into $g=\gcd(n,L)$ cycles of $L/g$ turns. Here 13 is coprime
to both 94 and 47. The first returns in turns are therefore 94 and 47.

### Why deletion works

A 1 followed by a 0 releases a two and immediately spends it. The output
is 01 and the supply is unchanged. Conversely an output 01 must have
come from 10. A blocked 0 would leave nothing to spend on the next bit.

That observation lets us match the input and output along the whole
walk. With the next bit at the front, the output of a visit reappears
exactly $n$ visits later. Removing every 10 in the incoming stream
matches removing every 01 in the outgoing stream. The shorter walk
obeys the same exchange rule. The mandatory pairs account for the
change from 10 to 01. The extras simply repeat around the shorter
queue. [See the indexing and the converse construction](STREAMS.md).

## Finding a period from any start

Look for a blocked zero during the first $2n$ visits. If there is one,
start reading the queue at that visit. This changes the starting point
on the visit cycle and leaves its period unchanged. Append a zero
before each pass, starting with the first one.
The shorter word starts at a blocked zero too. The budget drops by the
number of pairs removed, so at most $b$ passes suffice. Work backwards
through the recorded layers and apply the turn conversion once at the end.

If all $2n$ visits succeed, every bit has been flipped twice. The word
has returned, and determinism ensures there will never be a block.
A single turn complements every bit, so its least period is two.
The zero-budget case is the single all-low word with period one.

## Counting all the cycles

Take a partition of $b$ with largest part $a$. Its column heights are
$H_i$, the number of parts at least $i$. Write $m_i=H_i-H_{i+1}$ for the
number of parts equal to $i$, taking $H_{a+1}=0$.

A pass removes $H_i$ pairs after appending one zero. By the
[spacing rule](STREAMS.md#reading-a-single-finite-word), the new width
and the number of extra pairs in its gaps are

$$
h_0=n,\qquad h_i=h_{i-1}+1-2H_i,\qquad M_i=m_i.
$$

A blocked cycle has a surviving zero at every pass. The widths strictly
decrease, and the last is $h_a=n+a-2b$. Thus **keep precisely the
partitions with $n+a>2b$** for the blocked calculation. Positivity of
the last width guarantees all the others are positive. Conversely start
at the all-zero word of length $h_a$ and perform the inverse steps.
At each one, any nonnegative $h_i$-tuple summing to $m_i$ works. This
constructs a blocked cycle for every retained partition. The omitted
starts are exactly the unblocked ones.

At $n\ge2b-1$ this agrees with the [partition theorem](PARTITIONS.md).
At equality and $b>0$ the only omitted partition is all ones. The two
alternating words have no block, as the [two-turn test](THEORY.md#the-two-turn-criterion)
also shows by confining the heights to $b-1,b$. For smaller $n$ we
count all unblocked starts separately.

### Number of patterns of each repetition length

Let $h=h_i$ and $M=m_i$. For $d$ dividing $h$, a pattern whose period
divides $d$ has $h/d$ identical blocks. If $h/d$ does not divide $M$,
there are none. Otherwise each block distributes $Md/h$ identical marks
among $d$ labelled positions. The number of patterns is

$$
B_d=\binom{Md/h+d-1}{d-1}.
$$

Compute in order of increasing divisor, setting $B_d=0$ in the
impossible cases. The count with **least** period $d$ is

$$
N_d=B_d-\sum_{e\mid d,\ e<d}N_e.
$$

When $M=0$ the sole pattern has period one. For each shorter visit cycle
of length $L$, the $L N_d$ choices of starting phases fall into groups
of $P=\operatorname{lcm}(L,d)$. Thus each shorter cycle contributes

$$
\boxed{\frac{L N_d}{P}\text{ cycles of length }P+2I}
$$

with the same update of $R$ as before. Sum multiplicities when outcomes
coincide. The base is one visit cycle with $(L,R)=(1,0)$.

For the two starts at 1,301, the inner layer has six indexed patterns,
all of period three. They give two shorter cycles of length seven.
At the outer layer three patterns are opposite pairs and the remaining
18 have full period. So the partition $2+2+1+1$ accounts for

- $2\cdot7\cdot3/21=2$ cycles of length **47**,
- $2\cdot7\cdot18/42=6$ cycles of length **94**.

Together they contain 658 starts. How many 94-turn cycles are there
across *all* partitions? Two more come from $5+1$. That brings the
total to eight. [Lean checks both contributions](lean/SpectrumExamples.lean).
This is why counts for equal periods must be added even when their
partitions and descent counts differ.

### Counting unblocked cycles

For the turn census, subtract the number of blocked starts from
$\sum_{j=0}^b\binom nj$ and divide the remainder by two. The existing
[walk count](check.py) gives an independent check.

For the finer visit census, an unblocked stream satisfies
$x_{t+n}=1-x_t$. Its least period is even, say $2d$, with $d\mid n$
and $n/d$ odd. Indeed a shift by $n$ acts as the element of order two
in the cyclic group of shifts of the primitive word. Conversely a
$d$-bit word followed by its complement and repeated satisfies the
shift condition whenever $n/d$ is odd.

Every length-$n$ window then contains $(n-d)/2$ ones in its complete
$2d$-blocks, plus the ones in a length-$d$ window. All windows fit
the budget exactly when the $d$-bit word can flip unblocked at budget
$b-(n-d)/2$. This condition suffices because an illegal rise would
exceed the budget in the next window. Use the two-turn walk count at
that smaller size, or $2^d$ if the smaller budget is at least $d$.
Each word determines a unique length-$n$ start and is recovered from
its first $d$ positions. Subtract the already counted starts of periods
$2e$ for proper divisors $e$ of $d$ with $n/e$ odd, then divide by
$2d$ to count visit cycles. No unblocked words exist when $2b\le n$.

## All 2,510 starts at twelve pairs and six twos

Here every visit cycle contains a block. The seven families of the
[five-twos calculation](FIVE-TWOS.md) have become eleven. Each row
counts **turn** cycles after applying the stride rule.

| Partition | Starts | Turn cycles |
| --- | ---: | --- |
| 6 | 18 | 6 of length 3 |
| 5 + 1 | 161 | 1 of length 161 |
| 4 + 2 | 104 | 8 of length 13 |
| 4 + 1 + 1 | 496 | 16 of length 31 |
| 3 + 3 | 30 | 6 of length 5 |
| 3 + 2 + 1 | 468 | 12 of length 39 |
| 3 + 1 + 1 + 1 | 609 | 21 of length 29 |
| 2 + 2 + 2 | 28 | 4 of length 7 |
| 2 + 2 + 1 + 1 | 333 | 9 of length 37 |
| 2 + 1 + 1 + 1 + 1 | 250 | 10 of length 25 |
| 1 + 1 + 1 + 1 + 1 + 1 | 13 | 1 of length 13 |
| **Total** | **2,510** | **94 cycles** |

The 609 starts recover the earlier [multiset example](MULTISETS.md).
The partition $3+2+1$ gives a single visit cycle of length 468.
Its three inverse steps take the visit period from 1 to 5 to 38
to 468. Since a turn jumps twelve places, it produces twelve
cycles of length 39.

## A first return after more than a billion turns

For the binary model at 100 pairs and 18 twos there are 38,966,353,728,263,234,326 legal
starts. The calculation predicts 451 distinct turn periods. The longest
is **1,190,030,047 turns**, with four cycles of that length. Its
partition is $7+5+3+2+1$.

Here is one such start. Raise precisely the following positions,
numbered from one. No free twos remain.

```text
2, 4, 5, 8, 9, 10, 14, 15, 16, 17, 18, 24, 25, 26, 27, 28, 29, 30
```

The [independent simulation](long_return.cpp) checks this start
at **every turn** up to its first return. It precomputes how ten
consecutive bits change for each incoming supply, then uses ten
such lookups per turn. It uses no partition information. This
verifies the example directly. The [growth proof](GROWTH.md) shows
that one choice of spacing per partition suffices to find the maximum.
[Lean checks all 385 candidates](lean/Billion.lean), proves that
exactly four cycles attain the maximum and verifies this
[particular starting word](lean/BillionWord.lean).

## Reproduce the results

From the repository root with Python 3.10 or later, the following
code computes the worked example and full turn counts.

```python
from elimination import layers, period, spectrum

# In the simulator the first visit reads the least significant bit.
start = int("0100110011010"[::-1], 2)
print(layers(start, 13, 6))
print(period(start, 13, 6))                 # 94
print(sorted(spectrum(12, 6).items()))     # (turns, cycles)
large = spectrum(100, 18)
print(max(large), large[max(large)])       # 1190030047 4
```

The number of partitions grows with the budget. The method avoids
enumerating all words, and its cost still depends on the number of
partitions and repetition lengths.

```sh
python3 elimination_checks.py
python3 spacing_figure.py
c++ -O3 -std=c++17 long_return.cpp -o /tmp/long_return
/tmp/long_return
cd lean
lake build
```

- [Python checks](elimination_checks.py) compare the predicted visit
  and turn counts with simulation at every positive budget through
  18 pairs, covering 4,980,717 starts on 171 grids. They check the
  individual period algorithm at **every** word through 15 pairs
  and one word per visit cycle at 16–18 pairs.
- [Halving.lean](lean/Halving.lean) verifies both lists of summands,
  their common sum, their probe totals and both least return times.
  [SixExample.lean](lean/SixExample.lean) certifies all 94 turn cycles
  at twelve pairs, including disjointness and exact coverage.
- [Elimination.lean](lean/Elimination.lean) proves the local exchange
  and insertion rules, the probe recurrence and the joint-period
  lemma. [Lift.lean](lean/Lift.lean) proves that the first joint return
  lifts to the first return of the expanded walk.
- [Counting.lean](lean/Counting.lean) proves the multiplicity formula by
  induction on the layers. [Spectrum.lean](lean/Spectrum.lean) proves
  the general turn census, including the unblocked contribution. The
  statement `general_counting` gives one representative per cycle of the
  requested least period under the original turn function.
- [SpectrumExamples.lean](lean/SpectrumExamples.lean) checks the formula
  at twelve and thirteen pairs. [Billion.lean](lean/Billion.lean)
  proves the maximum and multiplicity at 100 pairs. The Python code
  and the finer unblocked visit-period calculation remain outside
  the formal proof.

## Context and scope

Removing simultaneous 10 pairs and recording extra insertions are
established techniques for periodic box–ball systems. See Kirillov
and Sakamoto, [*Relationships Between Two Approaches*](https://arxiv.org/abs/0902.2286),
especially [section 2](https://arxiv.org/pdf/0902.2286#page=2).
Kuniba, Takagi and Takenouchi also study
[periods and symmetries using the Bethe ansatz](https://arxiv.org/abs/math/0602481).

Here the stream is indexed by **successive visits** in the
[disjoint-pair problem](THEORY.md#disjoint-pairs). Its unknown period
can be much longer than the number of pairs. The proof derives the
shorter queue width, the periodicity of the extra counts and the
cycle multiplicities for this exchange rule with a shared supply.
This working note has not been peer reviewed and makes no claim of
priority. It gives no conclusion about the distribution of primes.
