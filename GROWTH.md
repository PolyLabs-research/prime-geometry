# How long can we wait for a sum to come back?

Give the walk six spare twos and 72 pairs. Even the slowest start comes
back after **5,321 turns**. Add one pair and the longest wait jumps to
**84,114 turns**. Why does one position make such a difference?

![At six twos each width gives one maximum. The 5+1 partition wins seven times, most recently at 72 pairs. From 73 pairs the 3+2+1 partition always wins and follows nine curves.](figures/growth.svg)

A turn visits every pair once in order. A high choice moves down and
releases a two. A low choice moves up if a two is free. Otherwise it
stays low and we call that visit **blocked**. A legal start has at most
$b$ high choices among $n$ positions. Let $T_b(n)$ be the largest
**first** return time, measured in whole turns, among all those starts.

We can answer two different questions. The budget determines the power
of $n$ in the growth law. Common divisors determine how much of a
particular long period survives when we count whole turns.

[Lean proof](lean/Growth.lean) · [Exact six-twos result](lean/SixMaximum.lean)
· [Calculator](growth.py) · [Counting background](ELIMINATION.md)

## The exponent changes at triangular numbers

**Theorem.** Fix $b$. Let $k$ be the largest integer with
$1+2+\cdots+k\le b$. Then

$$
\boxed{T_b(n)=\Theta_b(n^k),\qquad
k=\left\lfloor\frac{\sqrt{8b+1}-1}{2}\right\rfloor.}
$$

The notation means there are positive constants depending only on the
budget that bound the ratio $T_b(n)/n^k$ above and below for **every**
sufficiently large $n$. This leaves room for big jumps between neighbours.

| Spare twos | Exponent | First partition reaching that exponent |
| ---: | ---: | --- |
| 0 | 0 | empty |
| 1–2 | 1 | 1 |
| 3–5 | 2 | 2 + 1 |
| 6–9 | 3 | 3 + 2 + 1 |
| 10–14 | 4 | 4 + 3 + 2 + 1 |
| 15–20 | 5 | 5 + 4 + 3 + 2 + 1 |
| 21–27 | 6 | 6 + 5 + 4 + 3 + 2 + 1 |

The stronger result concerns **every individual partition**. If it
contains $r$ distinct part sizes, every realized spacing pattern for it
has a first turn period of order $n^r$. For example, $2+2+1+1$ has two
distinct sizes. Its [47-turn and 94-turn walks](ELIMINATION.md) share a
quadratic growth law. The partition $3+2+1$ has three distinct sizes,
so its growth is cubic.

The statement in [`longest_growth`](lean/Growth.lean) uses the integer
inequalities $k(k+1)\le 2b<(k+1)(k+2)$. For $n\ge4b$ and $n>0$ it proves

$$
n^k\le C(b,k)\,T_b(n),\qquad n\,T_b(n)\le(n+b)n^k.
$$

The first constant is intentionally loose. The proof below gives its
value and explains why it is independent of $n$.

## What happens at six twos?

The partition $3+2+1$ first fits at ten pairs. Each of its three
layers has exactly one extra pair, so the spacing has to run the full
width of that layer. Its first turn period is

$$
C(n)=\frac{n(n-1)(n-9)+72}{\gcd(n-5,4)\,\gcd(n,72)}.
$$

The only other partition that can win once $n\ge10$ is $5+1$. Its period is

$$
Q(n)=\frac{(n+1)^2-8}{\gcd(n-3,4)\,\gcd(n,7)}.
$$

| Pairs | $3+2+1$ | $5+1$ | Longest return |
| ---: | ---: | ---: | ---: |
| 10 | 81 | 113 | **113** |
| 12 | 39 | 161 | **161** |
| 13 | 174 | 94 | **174** |
| 36 | 947 | 1,361 | **1,361** |
| 72 | 4,474 | 5,321 | **5,321** |
| 73 | 84,114 | 2,734 | **84,114** |
| 74 | 175,601 | 5,617 | **175,601** |

**Complete rule.** At 6, 7, 8 and 9 pairs the respective maxima are
2, 13, 73 and 64. From ten pairs, $Q$ wins exactly at
**10, 12, 16, 18, 24, 36 and 72**. At every other width $C$ wins.

For a concrete test at 72 pairs, start with positions 2, 4, 5, 6, 7 and 8
high, counting from one. At 73 pairs, use positions 2, 4, 5, 8, 9 and 10.
Both start with the entire budget spent.

### Where the cubic comes from

Work from the innermost layer outwards. The three reduced widths are
$n-9,n-8,n-5$. Track the visit period $L$ and the number $R$ of
adjacent 10s within it, including the join. The first two steps of
the [period recurrence](ELIMINATION.md#build-the-period-back-up) give

$$
(1,0)\longrightarrow(n-7,1)
\longrightarrow(U,V)=((n-8)(n-5)+2(n-7),\ 2n-15).
$$

The outer step divides by $g=\gcd(U,n-5)=\gcd(4,n-5)$ because
$U=(n-5)(n-6)-4$. Before division its period is

$$
(n-3)U+2(n-5)V=n(n-1)(n-9)+72.
$$

Sampling once every $n$ visits divides the period again by its gcd
with $n$. Since $g$ is coprime to $n$, this second divisor is
$\gcd(n,72)$. At 72 the divisor from sampling is 72. At 73 it is one,
while the earlier divisor is four. This explains the jump.

For $5+1$, three intervening layers without extras take the inner
statistics from $(n-5,1)$ to $(n+1,1)$. The outer width is $n-3$.
It gives the numerator $(n+1)^2-8$ and first divisor $\gcd(n-3,4)$.
The stride contributes $\gcd(n,7)$.

### Why there are no later exceptions

[Lean bounds the nine other partitions](lean/SixOthers.lean) by
$n(n-1)-8$ using the recurrence before any common factors are removed.
An unblocked word has turn period two. The two factors of the cubic
denominator are coprime and each divides 72. For $n\ge84$ even the
cubic divided by 72 beats $(n+1)^2-8$. The kernel checks the remaining
74 comparisons from 10 through 83, including the bound on the other
partitions. See [the proof](lean/SixMaximum.lean) and
[the four smallest widths](lean/SixSmall.lean).

The divisor repeats every 72 widths. These are its frequencies after
the final exception.

| Divisor | 2 | 4 | 6 | 8 | 12 | 18 | 24 | 36 | 72 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Widths per 72 | 24 | 18 | 8 | 6 | 6 | 4 | 2 | 3 | 1 |

Thus $T_6(n)/n^3$ has no single limit. Its lower and upper limits are
$1/72$ and $1/2$. The two extremes follow along $144+72j$ and $74+72j$
respectively, for $j\ge0$. Lean checks the integer formulas, the
periodicity and the extreme progressions. The limit statement follows
by dividing the cubic numerator by $n^3$.

Is this repeating choice of curve special to six twos?
[The general proof and seven-twos example](QUASI.md) show what persists
when we change the budget.

## Proof of the general growth theorem

### Count the blocks

A [deletion pass](STREAMS.md) removes adjacent 10s. Let $H$ be the
height of the column being restored, $A$ the next column height and
$M=H-A$. The new queue has width $n$ and the shorter queue has width
$h=n+1-2H$. An extra pattern has least period $d$ dividing $h$.

Suppose the shorter walk has period $L$ visits, $R$ descents and $D$
blocked visits per period. Set $P=\operatorname{lcm}(L,d)$ and $z=P/L$.
The inserted 10s cannot block. Each surviving visit keeps its block
status, and the shorter walk is repeated $z$ times. The restored data
are therefore

$$
I=zR+PM/h,\qquad L'=P+2I,\qquad R'=I,\qquad D'=zD.
$$

The all-zero base has $(L,R,D)=(1,0,1)$. The important identity is

$$
\boxed{2hR+L=2AL+D.}
$$

It holds at the base. Multiply by $z$ and add $2PM$ to both sides to
obtain $2hI+P=2HP+D'$. Substituting $n=h+2H-1$ proves the identity
for the restored queue. Equivalently, $hL'=nP+D'$.
See [the invariant](lean/GrowthScale.lean) and
[the block count](lean/GrowthBlocks.lean).

Two useful divisibilities follow.

- At width $n$, the stride divisor $\gcd(n,L')$ divides $D'$.
- At an active layer, meaning $M>0$, the width $h$ divides $M D'$.
  Indeed $D'=(1-2A)P+2hzR$ and $h$ divides $PM$ because the number
  of extra insertions is integral.

### Each distinct part size contributes one power

A strict drop in column height is exactly a part size present among
the rows. Its size $M$ is that part's multiplicity. This correspondence
is [proved in Lean](lean/GrowthDegree.lean). Without extras the pattern
is constant, so $z=1$. With extras, $z$ divides $d$, which divides $h$.
This gives at most one factor of the original width $N$ per active layer.

For the lower bound, fix $N\ge4b$. All reduced widths are at least
$N-2b\ge N/2$. Any two widths differ by a positive integer at most $2b$.
The inner block count $D$ is the product of at most $b$ multipliers,
each dividing a different, strictly smaller width. For an earlier
width $h$, each such multiplier has gcd with $h$ at most $2b$, since
the gcd divides the difference of the widths. Thus

$$
\gcd(h,D)\le B,\qquad B=(2b+1)^b.
$$

At an active layer $h\mid MDz$, so also $h\mid\gcd(h,D)Mz$. Hence

$$
N\le 2h\le 2B(2b+1)z.
$$

Consequently each strict drop forces a multiplier of order $N$.
The final stride can remove at most another factor $B$, by the same
overlap bound and the invariant. Since the visit period is at least
its block count, a label with $r$ active layers gives a turn period $T$
satisfying

$$
N^r\le C(b,r)T,\qquad C(b,r)=B\,[2B(2b+1)]^r.
$$

This argument covers all realized spacing patterns, including shorter
repetitions. It does not require selecting a sequence of favourable widths.

### An upper bound and an attaining family

The identity $hL'=nP+D'$ also gives a short upper-bound argument.
Divide by $hnD'$ and use $P=zL$ and $D'=zD$ to obtain

$$
\frac{L'}{nD'}=\frac{L}{hD}+\frac{1}{nh}.
$$

For widths $h_0=N,h_1,\ldots,h_a$ the base term is $1/h_a$.
Summing gives a final ratio of visit period to block count equal to
$N/h_a+\sum_{i=1}^a N/(h_{i-1}h_i)=1+O_b(1/N)$.
The block count is at most $N^r$. This already proves the required
upper order. A direct [Lean induction](lean/GrowthSharp.lean) gives
the explicit inequality $NT\le(N+a)N^r$.

Having $r$ distinct positive sizes costs at least $1+\cdots+r$ twos.
Conversely take the rows $k,k-1,\ldots,1$ and spend the leftover budget
on additional rows of length one. This keeps all $k$ sizes. The
[admissibility criterion](lean/Admissible.lean) ensures the partition
occurs for $N\ge2b$ and $N>0$. The empty budget gives just the fixed
all-low word. Together these facts prove the stated maximum.

## Finding the maximum without a full census

At every layer with extras, put them all in one gap. This realizes
period $h$. An empty pattern has period one. For a fixed partition,
**every other attainable turn period divides this one**.

To see why, compare the two walks from the inside out. Suppose the
chosen walk has both visit statistics multiplied by the same integer
compared with the other walk. Its next joint period is a multiple of
the other joint period, since both the visit period and the spacing
period are multiples. The formula for $I$ then scales by that same
new joint-period ratio, as does $P+2I$. Induction proves divisibility
of the visit periods. The turn periods inherit it because $n$ times
the turn period is the lcm of $n$ and the visit period.
[Lean proves this reduction](lean/GrowthFull.lean).

This allows [growth.py](growth.py) to test just one candidate per
admissible partition, plus period two when unblocked walks exist.
It can also reconstruct one starting word for each winner.

### What about the billion-turn example?

At 100 pairs and 18 twos, the 385 partitions suffice to prove that
**1,190,030,047 turns** is the longest first return. Only $7+5+3+2+1$
wins. Each part size occurs once, so all its spacing periods are forced.
Exactly **four cycles**, containing **4,760,120,188 starts**, attain
that period. The exponent for this budget is five.

Lean checks the [maximum and multiplicity](lean/Billion.lean) and the
[particular 100-bit starting word](lean/BillionWord.lean) in the
[earlier example](ELIMINATION.md#a-first-return-after-more-than-a-billion-turns).
The independent C++ simulation visits every turn of that example.

## Reproduce the results

Run from the repository root with Python 3.10+ and Lean 4.35.0.

```sh
python3 growth.py 72 6 --witness
python3 growth.py 73 6 --witness
python3 growth.py 100 18 --witness
python3 growth_checks.py
python3 growth_figure.py
cd lean
lake build
lake env leanchecker --fresh GrowthCheck
```

The [cross-checks](growth_checks.py) simulate every legal start through
14 pairs, compare 3,552 families with the full census through 24 pairs,
and check the two six-twos formulas against the partition search through
1,000 pairs. The Lean proofs use the original binary turn rule. The
Python implementation is checked separately.

These results concern the disjoint-pair walk at fixed budget. Related
period questions for periodic box–ball systems appear in
[Tokihiro and Mada, section 2](https://doi.org/10.1017/S0017089505002405).
The update here is the [ordered exchange with shared supply](THEORY.md#disjoint-pairs).
The results make no claim about prime distribution or priority.
Independent peer review is still welcome.
