# How long until the same primes come back?

**Working note · 31 December 2026 · Disjoint pairs**

Keep all five primes in the following sum. Can changing one permitted
exchange change the time it takes to return?

$$
5 + 11 + 31 + 41 + 73 = 161.
$$

Pair 5 with 3 and the choices come back in **two turns**. Pair it with
7 instead and the very same starting primes need **six turns**. The
other pairs stay fixed at $(11,13),(29,31),(41,43),(71,73)$, in that
order. A visit exchanges an upper prime for the lower prime and a two.
A lower prime moves up if a two is available. One turn visits the five
pairs from left to right, starting with the pair containing 5.

![Two rings encoding the same starting primes. Treating 5 as upper gives the alternating pattern 101010. Treating it as lower gives 001010.](figures/partner-of-five.svg)

A solid place holds a prime choice. Read clockwise from the top, with
1 for upper and 0 for lower. The dashed place records a spare two.
Rotate one place clockwise per turn. The first ring repeats after two turns. On the second ring the three
consecutive zeros have to travel all the way around. [Why the change
works for every odd size](#same-primes-different-return-time).

## Where do the other starts go?

Return to the [original five pairs](THEORY.md#disjoint-pairs),
$(11,13),(17,19),(29,31),(41,43),(59,61)$. These have the same
total of 161 with a different set of permitted choices. There are 16
starts when the all-low word has two spare twos. We know [why none returns after two
turns](THEORY.md#the-two-turn-criterion). How long do they take?

Start with 31 as the only upper prime. The first visit spends the last two. The second finds the supply empty. Visiting 31 releases another two, just in
time for 41 to become 43. Follow the next two turns and the original
choice comes back.

| Turn | Choices | Five primes | Spare twos |
| --- | --- | --- | ---: |
| 0 | `00100` | 11 + 17 + 31 + 41 + 59 | 1 |
| 1 | `10010` | 13 + 17 + 29 + 43 + 59 | 0 |
| 2 | `01001` | 11 + 19 + 29 + 41 + 61 | 0 |
| 3 | `00100` | 11 + 17 + 31 + 41 + 59 | 1 |

The other 13 starts split into a six-cycle and a seven-cycle. The picture
shows why. Read the five solid places clockwise, starting at the top.
A 1 in a dashed place represents a spare two. Each arrow moves the whole
ring clockwise by the stated amount.

![Three disjoint cycles at 161. Opposite marks on six places return in three turns, separated marks in six, and adjacent marks on seven places in seven.](figures/three-cycles.svg)

## Two spare twos give a complete answer

Write the choices in visit order, with 1 for the upper member. Let $n$
be the number of disjoint pairs and $b$ the number of twos available
when every choice is low. A legal word has at most $b$ ones. A visit
changes a 1 to 0 and returns a two. It changes a 0 to 1 if a two is
free. Otherwise the 0 stays put. A turn makes all $n$ visits in order.
The **period** is the least positive number of turns restoring the word.

**For $b=2$ and every $n\ge 2$, there are exactly
$\lfloor n/2\rfloor+1$ cycles.** The table gives the whole distribution.

| Number of pairs | Period | Number of cycles |
| --- | ---: | ---: |
| Even | $(n+2)/2$ | $2$ |
| Even | $n+1$ | $(n-2)/2$ |
| Odd | $(n+1)/2$ | $1$ |
| Odd | $n+1$ | $(n-3)/2$ |
| Odd | $n+2$ | $1$ |

### Building the two rings

A visit can be viewed as taking the first bit off a queue and appending
its updated value. After $n$ visits the queue faces the original order.
Draw that queue as the visible part of a ring. There are two cases.

1. **Separated ones.** Two nonadjacent ones in the word, or a single
   interior one, determine a ring of $n+1$ places. Append a 0 in the
   first case or a 1 in the second. The two ones are separated even
   across the join.
2. **Adjacent ones.** For two adjacent ones append `00`. For a lone
   first or last one append `01` or `10`, respectively. For the empty
   word append `11`. These are all $n+2$ placements of an adjacent pair
   on a ring of $n+2$ places.

Every start determines exactly one ring with a marked starting position.

### Why a visit slides the window

The hidden places follow the visible word and wrap round to precede it.
Their ones count the available twos. We need the updated bit to equal
the first hidden bit, so that the visible window advances one place.

On the first ring a visible leading 1 has a 0 just behind it. A leading
0 goes up exactly when the one hidden place holds a 1. On the second
ring a leading 1 has a 0 two places behind it. For a leading 0, if the
immediately preceding bit is 1, its partner must lie one step further
back. Thus a leading 0 has a two available exactly when the first hidden
place holds a 1.

This proves the sliding rule at every visit. Advancing the window $n$
places has the same effect as rotating the ring clockwise by one or two
places respectively, leaving the visible positions fixed.

On the first ring the shorter distance between the ones can be any
integer from 2 to $\lfloor(n+1)/2\rfloor$. All placements of a fixed
distance form one cycle. Each has period $n+1$ except when the ones
are opposite, when a half-turn suffices. On the second ring a step of
two visits every placement if $n+2$ is odd and every other placement
if it is even. This proves the table.

## Same primes, different return time

**Partner-switch theorem.** Take $n=2m+1$ disjoint pairs with $m\ge1$.
Use the alternating start $1(01)^m$ and no free twos. Suppose one of
the upper choices is 5 from the pair $(3,5)$. Replace that pair by
$(5,7)$ and retain 5. Require the other pairs to be disjoint from
$\{3,5,7\}$. Then the least period changes from **2** to **$n+1$**.

The total, the actual starting primes and their order all stay fixed.
The all-low sum goes up by two, so the budget drops from $m+1$ to $m$.
Both starts have zero free twos. The change turns exactly one 1 into a 0.

Append a 0 to each starting word to record the free supply. The first
ring alternates perfectly. The second has a unique gap of three zeros
between successive ones, with only single zeros elsewhere. This also
works when $m=1$, with just one remaining 1. Both rings have separated
ones, so the one-hidden-place argument applies at either budget. Each
turn rotates the ring by one place. The unique gap forces the second
ring to go all the way around. A visible word determines the omitted
bit by subtracting its weight from the budget, so it cannot return
before the ring does.

In the opening example the two encodings follow these paths.

| Pair containing 5 | All-low sum | Budget | Choices until the first return |
| --- | ---: | ---: | --- |
| $(3,5)$ | 155 | 3 | `10101 → 01010 → 10101` |
| $(5,7)$ | 157 | 2 | `00101 → 00010 → 10001 → 01000 → 10100 → 01010 → 00101` |

[Lean proves the period change](lean/Switch.lean) for every upper
position in the alternating binary word. The prime interpretation is
conditional on having the required disjoint pairs. The proof does not
assume an unlimited supply of twin primes.

## Which periods are possible with other budgets?

Suppose $1\le b$ and $2b\le n$. The old two-turn criterion rules out
period two, and a fixed word is impossible since some bit always changes.
For a period $k$, call the range $kb<2(n+1)$ **short**.

**Short-return theorem.** Set

$$
k_0=\lfloor n/b\rfloor+1,\qquad d=k_0 b-n.
$$

The only possible short period is $k_0$. It occurs exactly when $d$
divides $b$. If it occurs, there are $d$ cycles of that period, containing
$k_0 d$ starts in total. Otherwise every period is at least
$\lceil 2(n+1)/b\rceil$.

For example, seven pairs and three twos give $k_0=3$ and $d=2$.
Two does not divide three, so even a five-turn return is impossible.
The actual periods are 8, 8, 10 and 38. Add one pair and the candidate
period remains three, but $d$ drops to one and a three-cycle appears.

The proof also settles periods three and four **for every**
$1\le b\le n$. For $k=3$ or $4$, there are exactly $kb-n$ cycles of
least period $k$ if $kb-n$ is a positive divisor of $b$, and zero otherwise.

### Count upper choices down the columns

Write the $k\ge3$ successive words of an orbit as rows, indexed
cyclically by $t$. For a given column let $x_t$ be its bit before the
visit in row $t$, and $f_t$ the number of free twos at that moment.
Each bit is visited just once per row. Its new value is $x_{t+1}$.
Thus

$$
x_{t+1}=1 \iff x_t=0\text{ and } f_t>0,
\qquad f'_t=f_t+x_t-x_{t+1},
$$

where $f'_t$ is the supply after that visit. The total $D=\sum_t f_t$
stays constant from column to column. At the end of the word the rows
shift by one, preserving this total too.

Let $u_j$ count the ones in column $j$. Reading the initial supply
across rows gives

$$
kb = D + \sum_{j=1}^n u_j.
$$

Some visit changes a bit, and over a full cycle a rise must occur.
Thus $D>0$. A column of zeros would force every $f_t=0$, so $u_j\ge1$.
Each 1 requires a rise in the preceding row, and these rises require
distinct rows with positive supply. Consequently $u_j\le D$.

If every column has at least two ones then $kb\ge 2n+2$.
So every short cycle has a column with exactly one 1. For three rows
this also follows directly since consecutive ones in a column are
impossible. With four rows, if every column has two ones, they all
alternate, restoring the whole word after two rows. That contradicts
least period four.

### A single upper choice forces the next column

Suppose the only 1 is in row $p+1$. Row $p$ raises a bit, so $f_p>0$.
All rows other than $p$ and $p+1$ are blocked. Hence the entire supply is in
two neighbouring rows, $p$ and $p+1$. The visit transfers a single two
from the former to the latter.

The next column can have at most one 1. Two rises would need two
nonconsecutive positive rows, since a rise is followed in that column
by a descent. The only possible positive rows are neighbours. Since no
column is empty, there is exactly one 1 again. At the end of a word the
next column is the first column with the rows shifted, so this reasoning
propagates round the entire orbit. In particular $D=kb-n$.

As long as row $p$ has supply left it must be the source again. Once
it empties the source moves to $p+1$. For each choice of source there
are $D$ possible splits, from $(D,0)$ to $(1,D-1)$. These $kD$ distinct
states form a single directed circuit. It takes $D$ visits to move the
whole pattern forward by one row.

### Closing the circuit and counting starts

After $n$ visits the supply in each row must equal the starting supply
in the **next** row. As a vector this is a shift **backwards** by one
row, equivalent to going back $D$ steps on the circuit. Thus

$$
kD\mid n+D=kb \quad\Longleftrightarrow\quad D\mid b.
$$

In particular $1\le D\le b$, forcing $k=\lfloor n/b\rfloor+1$ and
$D=d$. This candidate lies in the short range since $k b\le n+b$.

Conversely, assume $k\ge3$, $D=kb-n>0$ and $D\mid b$. Start at any
of the $kD$ splits and follow the transfers for $n$ columns. Put each
column's 1 in the row that receives the two. The divisibility condition
gives the required end shift. To check that the prescribed counts really
are the free twos, let $N_t$ be the number of ones in row $t$ and $F_t$
its initial supply. Summing the transfers along a row gives

$$
F_{t+1}-F_t=N_t-N_{t+1}.
$$

Therefore $F_t+N_t$ is constant. Its sum over rows is $D+n=kb$, so
the constant is exactly $b$. The constructed rows are legal and every
visit acts as prescribed. No smaller period is possible since the single
1 in a column would then repeat. Distinct initial splits give distinct
starts because one word determines all its successive turns and supplies.
This proves both directions and the count.

The receiving row stays the same for $D$ columns, then advances. Reading
one row therefore gives a practical construction of all $kD$ starts.
Take every length-$n$ window of the repeating pattern
$1^D0^{(k-1)D}$, using one offset per place in the pattern.

## What happens exactly at the boundary?

For $n\ge 2b$ the bound $kb=2(n+1)$ can be attained. The five-pair
six-cycle in the diagram is an example with $b=2$ and odd $n$.
When $k=2(n+1)/b$ is an integer, **there are $\lfloor(k-3)/2\rfloor$
cycles of this period if $b$ is even, and none if $b$ is odd.**

A single 1 in a column would force $kb\le n+b$, so equality requires
$D=2$ and every $u_j=2$. Each positive unit of supply must be used for
a rise, giving $f_t=x_{t+1}$ and $f'_t=x_t$. The next column is therefore
the previous column shifted forward by one row. After $n$ shifts the join
to the next turn requires the first column to be unchanged by a shift
of $n+1$ rows. Its least period is $k$, because all other columns are
its shifts. Hence $k\mid n+1$, forcing $b$ even.

Conversely, take a circular word of length $k$ with two separated ones
that are not opposite. Its least period is $k$. Repeat it $b/2$ times
to form a ring of length $n+1$ with $b$ ones. The one-hidden-place proof
above uses only the separation of the ones and still applies. Distinct
visible starts determine the omitted bit from their weight. Up to
rotation the shorter distance runs from 2 to $\lfloor(k-1)/2\rfloor$.
The first column determines every other column by shifting, and rotating
it just chooses a different starting row in the same orbit. Each distance
therefore gives exactly one cycle, proving the formula.

## Scope and checks

These arguments concern the [disjoint pairs](THEORY.md#disjoint-pairs)
and the fixed visit order repeated every turn. They depend on the common
gap of two. They say nothing about how frequently twin primes occur.
The overlapping chains use a different update rule. The follow-up notes
give the complete cycle lengths for [three](THREE-TWOS.md), [four](FOUR-TWOS.md) and
[five spare twos](FIVE-TWOS.md). The [multiset rule](MULTISETS.md)
accounts for some families at higher budgets.

- [Python](short_returns.py) compares predicted starts and periods with
  the original [turn](check.py) for every $1\le b\le n\le16$. It also
  checks 275 constructed switches for odd sizes 3 through 45.
- [Lean](lean/README.md) checks the single-column transfer, the arithmetic
  implications, the ring updates, the partner switch and finite examples. The full
  classification and counting arguments above are written proofs.
- This working note has not been peer reviewed. We make no claim of priority.
