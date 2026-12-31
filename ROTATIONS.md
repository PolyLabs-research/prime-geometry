# Two families of cycles at larger budgets

How can a short rotation explain a long walk? At ten pairs and five spare
twos, seven carefully chosen words account for **104** starts. The
rotation tells us which of those seven words comes next. The time
between them gives the cycle lengths.

These are two families for the [disjoint pairs](THEORY.md#disjoint-pairs).
They do not in general exhaust the starts. The proofs use only the
binary exchange rule, so any interpretation with primes requires the
specified pairs to exist.

## Visits, turns and returns to a chosen set

Number positions from 1 to $n$ in visit order. A 1 selects the upper
member of a pair. The budget $b$ is the number of twos when all choices
are low. A word of weight $w$ has $b-w$ free twos.

Read the word as a queue, with the next position to visit at the front.
One visit removes the front bit and appends its updated value.

- A 1 emits 0 and releases a two.
- A 0 emits 1 if a two is free **before** the visit, and emits 0 otherwise.

Call this map $V$. It is a permutation because a visit to the first
position is an involution and rotating the queue is reversible.
One ordinary turn is $V^n$, since every position has then been visited
once and the queue is back in its original order.

Choose a set of words, called a *section*, and start inside it. Record
the next word in the section and the number of visits it took to reach
it. A cycle of this return map gives one whole visit cycle. Its length
is the sum of the recorded times, since a return to the starting word
must be a return to the section.

A visit cycle of length $P$ gives $g=\gcd(P,n)$ turn cycles, each of
length $P/g$. Indeed, a turn moves $n$ places round those $P$ words,
so the least positive number of turns is the least $k$ for which
$P$ divides $kn$.

## Family 1. One upper choice

Take $b\ge 3$ and $n\ge b+1$. Write $E_j$ for the word with its only
1 at position $j$. Use the section

$$
E_3,E_4,\ldots,E_{n-1}.
$$

Put $N=n-3$ and $s=b-2$. Label $E_j$ by $y=j-3$ on the circle
$0,\ldots,N-1$. At each return, **subtract $s$ modulo $N$**.
A step costs $n+b-1$ visits, plus two more if it wraps past zero
($y<s$).

| Starting position | Next position | Visits |
| --- | --- | --- |
| $b+1\le j\le n-1$ | $j-s$ | $n+b-1$ |
| $j=b$ | $n-1$ | $n+b+1$ |
| $3\le j<b$ | $j-s+N$ | $n+b+1$ |

### Proof of the return times

Let $a=b-1$ be the free supply at the start. During the first $n$
visits the emitted bits are precisely the word left in the queue.

**If $j\ge b$**, the first $a$ visits spend all the free twos.
The original 1 releases a two at visit $j$, spent at $j+1$. Hence the
emitted ones are at positions $1,\ldots,a$ and $j+1$. Removing the
leading $a$ ones takes another $a$ visits and leaves $E_{j-s}$. There
has been no intermediate singleton. Before the original 1 leaves,
the queue already contains at least two new ones, and the last of
the leading ones has to leave to reduce the weight to one.

For $j=b$ that singleton is $E_2$. We deliberately left it out of the
section. Its first zero rises and its 1 falls, so two more visits give
$E_{n-1}$. There is no other intervening singleton.

**If $3\le j<b$**, the 1 releases a two before the supply runs out.
The first $n$ visits emit

$$
1^{j-1}\,0\,1^{b+1-j}\,0^{n-b-1}.
$$

Both runs of ones have length at least two. The first $j-1$ ones now
fall, the intervening zero rises, and the second run falls. Those
$b+1$ visits emit just one 1, at the $j$th visit, leaving it at
$n-(b+1)+j=j-s+N$. The weight first drops to one on the last visit.
This proves the table, including the case $n=b+1$ when every step wraps.

### Number and length of cycles

Let $h=\gcd(N,s)$. Repeated subtraction splits the section into $h$
cycles of $N/h$ positions. Each has $s/h$ wraps, because the total
subtraction $(N/h)s$ must be cancelled by adding $N$ once per wrap.
Thus with

$$
L=(n-3)(n+b-1)+2(b-2)
$$

there are **$h$ visit cycles of length $L/h$**. This family accounts
for $L$ distinct starts.

## Family 2. Separated upper choices

Write $b=r+2$ with $r\ge1$ and take $n\ge2r+1$. Now choose all words
with exactly $r$ ones at positions

$$
2\le i_1<\cdots<i_r\le n-1,\qquad i_{j+1}-i_j\ge2.
$$

These starts have two free twos. Compress the required gaps by putting
$y_j=i_j-j-1$. The resulting labels are an arbitrary $r$-element subset
of $0,\ldots,M-1$ where $M=n-r-1$. Adding $j+1$ to the $j$th label in
increasing order reverses the encoding.

At each section return, **subtract one modulo $M$ from every label**.
If one label wraps, the step takes just two visits. Otherwise it takes
$n+2$.

### Proof of the return times

If $i_1=2$, the first zero rises and the first 1 falls. After two
visits the ones are at

$$
i_2-2,\ldots,i_r-2,n-1.
$$

These positions obey the same gap and endpoint conditions. The weight
after one visit was $r+1$, so this is the first return. The label 0
moves to $M-1$ and the other labels decrease by one.

If $i_1\ge3$, the first two zeros rise. Each original 1 then releases a
two which the very next zero spends. The endpoint and gap conditions
ensure that such a zero always follows. After $n$ visits the ones are
at $1,2,i_1+1,\ldots,i_r+1$. The two leading ones fall, leaving
$i_1-1,\ldots,i_r-1$. Every intermediate word had weight at least
$r+1$. This is the first return and every label decreases by one.

### Number and length of cycles

Take a subset of least rotation period $p$. This is the fewest unit
rotations that restore the subset. Among those $p$ steps there are
$pr/M$ wraps. To see this, follow all $M$ steps. Each of the $r$
labels wraps exactly once, and the pattern repeats $M/p$ times.
Consequently each rotation class gives one visit cycle of length

$$
P=p(n+2)-n\frac{pr}{M}.
$$

The whole family covers

$$
(n+2)\binom{M}{r}-n\binom{M-1}{r-1}
$$

starts. There is one return time for every subset, and the subsets
containing 0 save $n$ visits apiece.

When $r=1$ and $n\ge4$, both families describe the **same** visit cycle.
The second section includes $E_2$, which takes two visits to reach
$E_{n-1}$ in the first section. Both formulas give $n^2-n-4$ starts.
For $r\ge2$ the families are disjoint. Every cycle in the first family
visits a singleton, while the second family never drops below weight $r$.

## Worked example. Ten pairs and five twos

For the first family $N=7$ and $s=3$. The successive singleton positions
are

$$
3\to7\to4\to8\to5\to9\to6\to3.
$$

Three legs take 16 visits each and four take 14 each, giving 104 visits.
Stepping ten places at a time produces **two turn cycles of length 52**.

For the second family $r=3$ and $M=6$. The 20 three-element subsets of
six places include two alternating subsets of period two. The other
18 have period six. A period of one or three would require the number
of marks to be divisible by six or two, respectively.

| Section period | Rotation classes | Visit length per class | Resulting turn cycles |
| ---: | ---: | ---: | --- |
| 2 | 1 | $2\times12-10=14$ | 2 of length 7 |
| 6 | 3 | $6\times12-30=42$ | 6 of length 21 |

Together these two families account for $104+14+3\times42=244$ of
the $1+10+45+120+210+252=638$ legal starts. The [five-twos classification](FIVE-TWOS.md)
accounts for the remaining 394. The [multiset rule](MULTISETS.md)
combines both rotations and handles further budgets.
