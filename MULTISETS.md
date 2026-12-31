# When several high choices share one label

Take twelve pairs and a budget of six twos. Choose the higher members
of pairs 3, 5 and 10, leaving three twos free. We can predict the
**29-turn** return by following just three marks on five places.
Two marks begin on the same place.

Subtract 3, 5 and 7 respectively from the three pair numbers. That gives
the marks $0,0,3$. From there, move each mark back two places at a time.
A mark that passes zero on the way round costs two extra visits.

![The three marks start at 0, 0, 3. Moving back two places each time gives 1, 3, 3 then 1, 1, 4 then 2, 4, 4 then 0, 2, 2. The five steps cost 87 visits in total.](figures/multiset.svg)

This is a written proof for a family of cycles of the
[disjoint-pair rule](THEORY.md#disjoint-pairs). It combines the two
[earlier rotations](ROTATIONS.md) and allows both the number of high
choices and the free supply to vary. It classifies all cycles meeting
the specified set of words. Other cycles can occur at the same budget.

## Which words do we follow?

In a word of $n$ bits, a 1 marks a high choice. The budget $b$ counts
the twos available when all choices are low. Fix

$$
r\ge1,\qquad a\ge2,\qquad b=r+a,\qquad n\ge a+2r.
$$

Our *section* consists of the words with precisely $r$ ones, hence
$a$ free twos, at positions

$$
3\le i_1<\cdots<i_r\le n-1,\qquad i_{t+1}-i_t\ge2.
$$

Positions start at 1. A visit $V$ removes the first bit and appends
its updated value. A 1 becomes 0 and releases a two. A 0 becomes 1
if a two is free, spending it. Otherwise the 0 stays put. A turn
is $T=V^n$. We ask which section word comes next and how many
visits separate the two.

## The rotation rule

Put $q=n-2r-1$ and $s=a-1$, so $1\le s\le q$. Give each 1 the label

$$
y_t=i_t-2t-1.
$$

These labels satisfy $0\le y_1\le\cdots\le y_r<q$. Equally spaced
ones two places apart give equal labels. Conversely any multiset of
$r$ labels on $q$ places gives a unique section word. Sort the labels
and add $2t+1$ to the $t$th one.

**At each return, subtract $s$ modulo $q$ from every label and sort.**
If $K$ labels are below $s$, counting repetitions, this takes exactly

$$
n+a+2K\quad\text{visits}.
$$

Each of the $K$ labels wraps past zero. When $q=s$ all labels wrap,
the multiset stays put, and the return costs $2n$ visits.

## Why the rule works

### The first turn

Put $u=a+2K\le n$. We will show that after $n$ visits the output
has two parts.

1. Its first $u$ bits are ones except for zeros at $i_1,\ldots,i_K$.
2. Its remaining ones are at $i_t+1$ for $t>K$.

For $t\le K$, the bound $y_t<s$ gives $i_t\le a+2t-1$.
Before the $t$th original 1 is visited, there have been $i_t-t$ low
positions and $t-1$ releases. The $a+t-1$ twos supplied by then
suffice for all those low positions. Applying this estimate successively
to each gap shows that no low visit is blocked before $i_K$.

The last of those $K$ ones lies at or before $u-1$ if $K>0$.
The first later one lies at or after $u+2$ if $K<r$, since
$y_{K+1}\ge s$. Thus the first $u$ positions contain exactly $K$
ones. The $a+K$ twos supplied in that part pay for its $u-K=a+K$
low positions, including the last gap. This also covers $K=0$, when
the first $a$ zeros simply use the original supply.

The supply is now empty. Each later 1 pays for the very next 0,
which exists because the ones are separated and none is at the end.
This proves both parts of the output description.

The weight stays above $r$ throughout these $n$ visits. Indeed, after
$h$ visits in the first part with $z$ original ones processed, the
weight is $r+h-2z$. For $h>0$ we have $h\ge2z+1$ since $i_z\ge2z+1$
when $z>0$. In the second part the weight is either $b$ or $b-1$.

### Removing the first part

Process the first $u$ bits of that output. The zeros in this part
are separated, with a 1 immediately before each of them. Each zero
can therefore rise. Every 1 falls.

The new weight after all $u$ visits is $b-(u-K)+K=r$. Could the
section have been reached sooner? While a nonempty suffix of the
first part remains, the excess weight over $r$ equals the number
of ones minus the number of zeros in that suffix. It ends in 1,
and each zero can be paired with the 1 immediately following it.
The excess is nonnegative. Equality requires the suffix to consist
entirely of copies of `01`. Its second position is then high,
which excludes the word from the section. This is why the section
starts at position 3.

### Recovering the marks

The surviving ones are now at the following positions, in order.

| Original indices | New position | New index | New label |
| --- | --- | --- | --- |
| $K<t\le r$ | $i_t+1-u$ | $t-K$ | $y_t-s$ |
| $1\le t\le K$ | $n-u+i_t$ | $r-K+t$ | $y_t-s+q$ |

The first row gives the later marks shifted towards the front. The
second gives the newly raised marks at the back. Substitution of
$u=a+2K$ into the label definition gives the last column.
The new labels belong to $0,\ldots,q-1$ and are already sorted.
Thus the word is in the section, and the total cost $n+u$ is its
first return time.

## Periods and counts

Let $p$ be the least number of rotations by $-s$ that restore one
multiset. Each step subtracts $rs$ from the sum of the labels before
wrapping, and each wrap adds $q$. Hence over $p$ steps there are
$prs/q$ wraps. The **least visit period** is

$$
P=p(n+a)+2\frac{prs}{q}.
$$

This is a first return to the starting word, since any return to
that word visits the section. The map $V$ permutes the words, so
each multiset cycle gives a distinct visit cycle. Each gives
$g=\gcd(n,P)$ turn cycles of length $P/g$.

To count the possible $p$ without following individual words, the
rotation of a single place has order $m=q/\gcd(q,s)$. For each
positive divisor $p$ of $m$, put

$$
d=\gcd(q,ps),\qquad c=q/d.
$$

The $p$th power of the rotation has $d$ cycles of $c$ places each.
A multiset fixed by this power must give the same multiplicity to
every place within each cycle. If $c$ does not divide $r$, there are
no fixed multisets. Otherwise distribute $r/c$ identical units among
the $d$ cycles. Thus the fixed count is

$$
F(p)=\begin{cases}
\binom{r/c+d-1}{d-1} & c\mid r,\\
0 & c\nmid r.
\end{cases}
$$

Process divisors in increasing order. Subtract from $F(p)$ the counts
of multisets of each **least** period properly dividing $p$. Divide
the remaining count by $p$ to get the number of visit cycles with
the period $P$ above.

As a check, there are $\binom{q+r-1}{r}$ multisets in the section.
Across all of them the $r$ marks are distributed equally over $q$
labels by symmetry. The $s$ labels that wrap therefore account for
a fraction $s/q$ of all marks. Summing the visit costs gives the
total number of starts in this family,

$$
(n+a)\binom{q+r-1}{r}+2s\binom{q+r-1}{r-1}.
$$

## Twelve pairs and six twos

Here $r=a=3$, $q=5$, $s=2$. The starting positions $3,5,10$ have
labels $0,0,3$.

| Labels at a section visit | Marks wrapping | Visits to next section word |
| --- | ---: | ---: |
| 0, 0, 3 | 2 | 19 |
| 1, 3, 3 | 1 | 17 |
| 1, 1, 4 | 2 | 19 |
| 2, 4, 4 | 0 | 15 |
| 0, 2, 2 | 1 | 17 |

The five steps take 87 visits. The first return in turns is
$87/\gcd(12,87)=29$. All 35 multisets have period five, since a
fixed one would need equal multiplicity on all five places. There
are seven visit cycles, hence **21 turn cycles of length 29**,
accounting for 609 starting words. Four circuits give 348 visits, or
29 complete turns. The [figure script](visit_figure.py) reads the five
stops from direct visits. The [verifier](cycle_spectrum.py) checks this
example and all eligible sections through 20 pairs.

## Relation to the earlier rotations

- At $r=1$ the multiset is one mark, exactly the first section of
  [Two families of cycles](ROTATIONS.md).
- At $a=2$ the second section of that note also includes words
  beginning with `01`. In its subset encoding, a unit rotation can
  bring a vacant label to zero because $n\ge2r+2$ leaves at least one
  vacancy. Therefore every one of those cycles reaches our smaller
  section too. At $n=2r+1$ our section is empty and the earlier
  argument still applies.
- For fixed $n,b$, different eligible values of $r$ describe disjoint
  families because the minimum weight over each visit cycle is exactly
  $r$. The rotation argument does not claim to describe every cycle
  at that budget.

The [partition theorem](PARTITIONS.md) gives another description when
$n\ge2b-1$. The family here has one part $a$ and $r$ parts of size one.
