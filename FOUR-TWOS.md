# Every cycle with four spare twos

With eight pairs and four twos, there are 163 legal starting words.
One cycle takes **59 turns**. It contains the word `01000000`, with
only the second pair high. Where does 59 come from?

The [three-twos argument](THREE-TWOS.md) follows what happens when only
one high choice remains. With four twos we also need to track pairs of
high choices. The two return calculations below, together with three
rotating rings, give the full list of periods. This is a written proof
for the [disjoint-pair rule](THEORY.md#disjoint-pairs).

## Visits and turns

Take $n\ge4$ pairs. A word has at most four ones, with one spare two
for each unused place in the budget. Number positions from 1 to $n$ in
visit order. Write $E_j$ for a word with its only 1 at $j$, and
$E_{i,j}$ for a word with ones at $i$ and $j$.

One visit $V$ removes the first bit and appends its updated value.
A 1 always becomes 0. A 0 becomes 1 if there is a spare two.
A visit permutes the words, since the update of the first bit is an
involution and the change of order is a rotation. A turn is $T=V^n$.

**To read the answer in turns**, replace each cycle of $L$ visits by
$g=\gcd(n,L)$ cycles of $L/g$ turns each. Indeed, a turn advances $n$
places around the visit cycle. The first return takes the least positive
$k$ for which $L$ divides $nk$.

If $n=4$, each visit flips its bit because a low choice always has
a two available. A turn complements the word, giving eight cycles of
two turns. In the rest of the proof assume $n\ge5$.

## Three rotating rings

Use a circular word of length $n+d$ with four ones. The first $n$
places are visible. The $d$ hidden places contain the spare twos.
Take each run of ones to have length exactly $d$, with at least $d$
zeros between successive runs, including across the join.

One visit advances the window by one place. To see this, look at the
$d$ places immediately behind the leading bit. These are the hidden
places in order. If the leading bit is 1, the bit $d$ places behind
it is 0. If the leading bit is 0 and any hidden bit is 1, the most
recent run of $d$ ones ends inside the hidden part. It must cover the
first hidden place. Thus the appended bit is always the first hidden bit. The visible word determines the whole marked ring, since
the next $d$ appended bits recover all the hidden places.

### A. Four isolated ones

Put $q=n+1$. The number of words on $q$ numbered circular places with
four separated ones is

$$
A=\frac{q}{4}\binom{q-5}{3}
 =\frac{(n+1)(n-4)(n-5)(n-6)}{24}.
$$

More generally let $S(r,w)=\frac{r}{w}\binom{r-w-1}{w-1}$ if $r$
is an integer at least $2w$, and zero otherwise. To count the placements,
mark one of the $w$ ones, choose its position, and split the $r-w$
zeros into $w$ positive ordered gaps. Divide by the $w$ possible marks.

A repeated block must repeat a number of times dividing four.
The table counts **starting words** by least visit period. Divide each
count by its period to get the number of cycles. Omit zero counts.

| Visit period | Starts |
| --- | ---: |
| $q$ | $S(q,4)-S(q/2,2)$ |
| $q/2$ | $S(q/2,2)-S(q/4,1)$ |
| $q/4$ | $S(q/4,1)$ |

For instance, the words made by repeating a block twice include all
those made by repeating one four times. This explains the subtractions.

### B. Two runs of two

Put $r=n+2$. Measure the shorter circular distance between the starts
of the two runs. There is one visit cycle of length $r$ for each
integer distance from 4 through $\lfloor(r-1)/2\rfloor$.
If $r$ is even, add one cycle of length $r/2$ for opposite runs.
Indeed the distance fixes the ring up to rotation, and only opposite
runs can swap under a rotation preserving the word.

There are $B=r(r-7)/2$ starts. With one run marked, its start has $r$
choices and the clockwise distance to the second start runs from 4
through $r-4$. Either run could have been marked.

### C. One run of four

The ring made of `1111` followed by $n$ zeros gives one visit cycle of
length $C=n+4$. Only a full revolution restores the unique run.

## D. Follow a single high choice

Start at $E_j$ with $2\le j\le n-1$. Stop the next time just one 1
is visible.

| Start | Next such word | Visits |
| --- | --- | ---: |
| $E_2$ | $E_{n-1}$ | 2 |
| $E_3$ | $E_{n-2}$ | $n+5$ |
| $E_j$ for $4\le j\le n-1$ | $E_{j-2}$ | $n+3$ |

- From $E_2$, append a 1 and then lower the original 1.
- From $E_3$, the first two visits append ones. The third frees another
  two, so visits four and five can both spend one. After $n$ visits the
  ones occupy $1,2,4,5$. Lower the first two, raise the intervening 0,
  then lower the next two. The newly raised bit is now at $n-2$.
- From $E_j$ with $j\ge4$, the first three visits use all three spare
  twos. The original 1 comes down at $j$ and funds a rise at $j+1$.
  After $n$ visits the ones occupy $1,2,3,j+1$. Lower the first three.

In each case the visible count stays above one between the stated
endpoints. For even $n$ the indices form one circuit. From 2 they jump
to the largest odd index, descend by twos to 3, then descend through
the even indices back to 2. Its length in visits is

$$
D=2+(n+5)+(n-4)(n+3)=n^2-5.
$$

For odd $n$ the even and odd indices form separate circuits.
The even circuit costs $2+(n-3)(n+3)/2$ visits. The odd one costs
$n+5+(n-5)(n+3)/2$. Each costs $D/2$.

## E. Follow two separated high choices

Now stop at words $E_{i,j}$ with $2\le i<j\le n-1$ and $j-i\ge2$.

| Start | Next such word | Visits |
| --- | --- | ---: |
| $E_{2,j}$ | $E_{j-2,n-1}$ | 2 |
| $E_{i,j}$ for $i\ge3$ | $E_{i-1,j-1}$ | $n+2$ |

In the first case a rise and a descent leave the two indicated ones.
In the second, the first two visits fill the budget. Each original 1
then pays for a rise immediately after it. The separation and the
interior positions ensure both rises fit. After $n$ visits the ones
occupy $1,2,i+1,j+1$. Lower the first two. In both cases at least
three ones remain visible at every intermediate step.

The distance $s=j-i$ ranges from 2 to $n-3$. At fixed $s$, the first
index descends from $n-1-s$ to 2. The two-visit jump then changes
the distance to $n-1-s$ and puts the first index at its largest value
for that distance. Thus each unordered pair of complementary distances
gives one circuit.

For distinct distances there are two short jumps and $n-5$ longer
stretches, since the two lists of first indices have $n-3$ entries
in total. Each such circuit costs

$$
M=4+(n-5)(n+2)=n^2-3n-6
$$

visits. There are $\lfloor(n-4)/2\rfloor$ such circuits. If $n$ is
odd the equal-distance case gives one more circuit of $M/2$ visits.
In total this accounts for $E=(n-4)M/2$ starts.

## Why these are all the cycles

The minimum number of visible ones on a visit cycle distinguishes
the three rings. A reaches three, B reaches two adjacent ones and C
reaches zero. Family D reaches one and E reaches two separated ones.
Within D and E, the tables give first returns to their indicated sets.
Different circuits cannot share any intervening state, since $V$ is
a permutation. Finally, substituting the five sizes gives

$$
A+B+C+D+E=1+n+\binom n2+\binom n3+\binom n4.
$$

This is the number of legal words. For $n=5$ both A and B are empty
and E has just one circuit of two visits. For $n=6$ A is empty and B
has just the two opposite runs. The turn periods at these small sizes
follow directly from the visit rule.

| Pairs | Turn periods with repetitions |
| --- | --- |
| 4 | Eight 2s |
| 5 | Eleven 2s and one 9 |
| 6 | Eight 2s, two 5s and one 31 |

## Eight pairs, all 163 starts

| Family | Starts | Visit periods | Turn periods |
| --- | ---: | --- | --- |
| A | 9 | 9 | 9 |
| B | 15 | 10, 5 | 5, 5, 5 |
| C | 12 | 12 | 3, 3, 3, 3 |
| D | 59 | 59 | 59 |
| E | 68 | 34, 34 | 17, 17, 17, 17 |

The long cycle through `01000000` comes from the successive singleton
positions $2,7,5,3,6,4,2$. Its visits cost $2+11+11+13+11+11=59$.
Since 8 and 59 are coprime, it takes 59 full turns to return as well.

[FourExamples.lean](lean/FourExamples.lean) checks all 163 starts and
the 13 turn cycles. The classification for all $n$ above is a written
proof. [Five spare twos](FIVE-TWOS.md) shows where a new distinction
between adjacent and separated choices enters at the next budget.
