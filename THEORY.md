# When does a sum of primes come back?

With five pairs of primes and two spare twos, none of the 16 possible
starts returns after two turns. One more two gives 26 starts, exactly
two of which return. The reason is easiest to see by tracking the
number of upper primes after each visit.

This is the mathematical argument from the PolyLabs Research note
[When does a sum of primes come back?](https://polylabs-research.net/prime-geometry).
The note has not undergone peer review. The [Python verifier](check.py)
reproduces the finite examples.

## Disjoint pairs

Choose one member of each of $n$ disjoint pairs $(p_i,p_i+2)$. When all
choices are low, the sum also contains $b$ copies of 2, with $1\le b\le n$.
Write a 1 for each upper choice and a 0 for each lower choice. A string
of height $h$ has $h$ ones and $b-h$ spare twos. The number of possible
starts is therefore

$$
\sum_{h=0}^{b}\binom{n}{h}.
$$

These are the first $b+1$ [layers of the binary cube](https://github.com/PolyLabs-research/geometry-atlas/blob/2527e45f6f7f4eac2a9931bae88a82455dd4fda0/docs/pascal/carries-report.md).
We count only
representations made from the specified pairs and the spare twos.

A **turn** visits every pair once, always in the same order. An upper
choice comes down and releases a two. A lower choice goes up and spends
a two if one is available. Otherwise the visit is **blocked** and
nothing changes. Each visit undoes itself if repeated immediately, so a
turn permutes the starts and every start belongs to a cycle.

For example, take $(11,13)$, $(17,19)$, $(29,31)$, $(41,43)$ and
$(59,61)$ in that order. The lower members sum to 157. With $b=2$ the
total is 161. Starting at `00000`, the first two visits give `10000`
and then `11000`. The third visit is blocked because both twos have
already been spent.

## The two-turn criterion

**At least one start returns after two turns if and only if $2b>n$.**
Returning means restoring every choice, since the numerical sum stays
constant throughout.

### Every visit must succeed

Suppose a start returns. Each pair has been visited twice, so it must
have flipped twice or been blocked twice. At least one pair flips.
Any initial upper choice must come down on its first visit, and if all
choices start low the first visit can spend a two.

Now suppose a pair was blocked twice. Read the order cyclically from
that pair to the next pair that flips. The supply is empty after each
block and every intervening visit is blocked. The next changing pair
must therefore come down on both visits. This is impossible because
after coming down once it stays low until its next visit. The cyclic
argument is valid across the end of the second turn because the start
has been restored.

### Which paths fit?

Imagine flipping every bit in the first turn, temporarily ignoring the
supply. Write $h_k$ for the height after $k$ visits, including the
starting height $h_0$. At the end of the turn every bit is reversed.
Repeating the same flips on this complement gives height $n-h_k$ at the
corresponding stage of the second turn. Both heights must fit, so

$$
n-b\le h_k\le b \qquad (0\le k\le n).
$$

Conversely, if the entire path lies in this strip, every proposed upward
step in either turn ends at or below $b$. A two is therefore available
before each such step. All flips succeed and the second turn restores
the start.

For a starting height $s$, the path takes $n$ unit steps and ends at
$n-s$. If it has $d$ downward steps, then $s+n-2d=n-s$, so $d=s$.
Thus every such path specifies a unique start. Put a 1 at precisely
the positions visited on downward steps. Counting paths for every $s$
in the strip counts all returning starts. The order assigns steps to
pairs and leaves the count unchanged.

When $2b\le n$, the strip contains at most one height and cannot
accommodate a step. When $2b>n$, the following paths fit.

- For $n=2m+1$, alternate between $m$ and $m+1$, starting at $m$.
  The last height is $m+1=n-m$.
- For $n=2m$, start at $m$ and alternate with $m+1$. The last height
  is again $m$.

This proves the criterion. At 161 the strip is empty. At 163 it
contains only 2 and 3, so alternation is forced. The two possible
starts, `10101` and `01010`, form a single cycle of length two.

## Where the Petersen graph appears

For $n=5$ and $b=2$, the same 16 labels describe products of signs in
the [Geometry atlas study of odd demicubes](https://github.com/PolyLabs-research/geometry-atlas/blob/2527e45f6f7f4eac2a9931bae88a82455dd4fda0/docs/symmetry/typeD-2-report.md#L26).
Take five signs $x_i=\pm1$ with
$x_1x_2x_3x_4x_5=1$. A label selects a subset $S$ of the five positions
and represents the function $\prod_{i\in S}x_i$. Complementary subsets
give the same function, so each product has a representative of size
at most two.

Multiplying by $x_i$ toggles position $i$. At `11000` the prime exchange
at position 3 is blocked, whereas sign multiplication gives

$$
x_1x_2x_3=x_4x_5,
$$

whose label is `00011`. In general, adding a third position to a
two-element set and taking the complement gives a disjoint two-element
set. Each of the three possible additions gives a different neighbour.
The ten two-element subsets, joined when disjoint, form the **Petersen
graph** with $10\cdot3/2=15$ edges. These edges occur only in the sign
calculation. At the same visits the prime sum stays put.

## Two pieces on a chain

For disjoint pairs the gap of two determines every move. Replacing
the primes by odd composites with the same gaps preserves all cycles.
When consecutive pairs share a member, a piece can move again during
the same turn. Of three successive odd numbers one is divisible by
three, so the only such triple of primes is 3, 5, 7. We can study
longer chains by using the site numbers alone.

Number the sites from 0 to $L$, with $L\ge1$. Each site represents a
number two greater than the previous one. Place two indistinguishable
pieces on the chain, allowing both to occupy the same site. There are $L$
spare twos when both pieces are at zero. Each step up costs one two,
so the possible positions form the triangle

$$
0\le i\le j,\qquad i+j\le L.
$$

For each $i$, the second index ranges from $i$ to $L-i$. The number
of positions is

$$
\sum_{i=0}^{\lfloor L/2\rfloor}(L-2i+1)
=\left\lfloor\frac{(L+2)^2}{4}\right\rfloor.
$$

One **sweep** visits the links $(0,1),(1,2),\ldots,(L-1,L)$ in order.
At each link all pieces on the upper site move down. Simultaneously,
as many pieces as possible move up using only the twos available
**before** that visit.

To check reversibility, let $a,c$ be the lower and upper occupancies
and $f$ the free supply. With $u=\min(a,f)$ the visit sends

$$
(a,c,f)\longmapsto(a-u+c,\ u,\ f-u+c).
$$

The next visit to this same link, if made immediately, raises exactly
$c$ pieces because $\min(a-u+c,f-u+c)=c$. It restores all three counts.
The sweep therefore permutes the triangle.

### The single-cycle criterion

Put $q=2L+1$. **One cycle visits the whole triangle if and only if**

1. $L$ is odd,
2. $q$ is prime, and
3. the least positive $r$ with $2^r\equiv\pm1\pmod q$ is $L$.

### Returning to the side of the triangle

If $i>0$, each piece moves down one site during a sweep. Its new site
is behind the advancing sweep, so it cannot move again. We can thus
follow just the successive visits to $(0,j)$ with $1\le j\le L$.
Every off-diagonal position reaches this side by repeated descent.

From $(0,0)$ both pieces climb together. If $L=2m$, they reach $(m,m)$
and descend together over successive sweeps to $(0,0)$. This separate
diagonal cycle rules out a single cycle. If $L=2m+1$, the last spare
two separates them at $(m,m+1)$. After $m$ more sweeps they reach
$(0,1)$. Thus for odd $L$ every cycle meets the chosen side.

Starting at $(0,j)$, the lower piece has $L-j$ twos for its climb.
Write $(0,j')$ for the next visit to the side.

| Condition | Position after one sweep | Next $j'$ |
| --- | --- | --- |
| $2j<L+1$ | $(j-1,L+1-j)$ | $L+2-2j$ |
| $2j>L+1$ | $(L-j,j-1)$ | $2j-L-1$ |
| $2j=L+1$ | $(j-1,j-1)$ | $1$ |

In the first case the climber reaches $j-1$ with $L-2j+1$ twos left.
The pieces exchange places across the next link, leaving the supply
unchanged. The climber spends the remaining twos above $j$. In the
second case it stops short of $j-1$ and the upper piece descends once.
In both cases subtracting the smaller final index from the larger gives
$j'$. At equality the climber reaches $j-1$ with nothing left. The
other piece comes down to join it. Here $L=2j-1$ is odd, so the
pieces return via $(0,0)$ to $(0,1)$.

### Doubling and opposite residues

Set $y=L+1-j$ and $y'=L+1-j'$. Substitution in the table gives

$$
y'=\min(2y,q-2y).
$$

The values $1,\ldots,L$ represent the nonzero residues modulo $q$ with
opposite residues identified. The map doubles a residue and selects
the smaller representative. For odd $L$, following each sweep cycle
from one side visit to the next gives exactly one cycle of this map,
since every sweep cycle meets the side.

If $q$ is composite, doubling preserves $\gcd(y,q)$ because $q$ is odd.
The class of 1 and the class of a proper divisor greater than 1 must
lie in different cycles. If $q$ is prime, every $y$ is invertible, so

$$
2^r y\equiv\pm y\pmod q
\quad\Longleftrightarrow\quad
2^r\equiv\pm1\pmod q.
$$

Every class therefore has the same period. One cycle covers the $L$
classes exactly when that period is $L$. Combined with the diagonal
argument, this proves the criterion.

## Examples and the three-piece limit

At nine links, $q=19$ and the first exponent is 9. A single cycle
visits all 30 positions. At fifteen links, $q=31$ is also prime, but
$2^5\equiv1\pmod{31}$. The 72 positions split into cycles of lengths
22, 24 and 26.

Keep nine links and nine twos at the origin, but add a third piece.
The same simultaneous rule gives seven cycles of lengths
**2, 4, 5, 5, 9, 13 and 15**. The two-piece criterion therefore does
not extend unchanged to three pieces. The prime in the criterion comes
from the chain length. These results make no prediction about the
location or abundance of twin primes.

Run `python3 check.py` with Python 3.10 or later. The [verifier](check.py)
compares direct turns with the path count for $2\le n\le12$ and
$1\le b\le n$, checks the two-piece criterion for $1\le L\le64$ and
reproduces the three-piece example.
