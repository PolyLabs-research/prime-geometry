# Where do the other 394 starts go?

Take ten disjoint pairs and a budget of five twos. There are 638 ways
to start. Following one high choice or three separated high choices
[explains 244 of them](ROTATIONS.md). How do we find the rest?

Look at a complete sequence of **individual visits**. Wait for the
number of high choices to reach its minimum. If two are left, are they
beside each other? This one distinction separates a family that returns
in 28 turns from one that takes 73. It matters at three high choices
too. The table gives the whole answer for ten pairs.

| High choices at the minimum | Starts | Visit cycles | Turn cycles |
| --- | ---: | --- | --- |
| None | 15 | 1 of length 15 | 5 of length 3 |
| One | 104 | 1 of length 104 | 2 of length 52 |
| Two adjacent | 56 | 1 of length 56 | 2 of length 28 |
| Two separated | 219 | 3 of length 73 | 3 of length 73 |
| One adjacent pair and a single | 93 | 1 each of lengths 62 and 31 | 3 of length 31 |
| Three separated | 140 | 1 of length 14 and 3 of length 42 | 2 of length 7 and 6 of length 21 |
| Four | 11 | 1 of length 11 | 1 of length 11 |

There are **24 turn cycles**. This note gives a written proof for any
number $n\ge5$ of [disjoint pairs](THEORY.md#disjoint-pairs). Some
rows are empty for small $n$.

## How to read the periods

Write 1 for a high choice and 0 for a low one. A word of weight $w$
has $5-w$ free twos. A visit $V$ reads and removes the first bit.
A 1 releases a two and puts a 0 at the back. A 0 spends a two and
puts a 1 at the back if possible. Otherwise it puts a 0 there.
This permutes the legal words because the initial update undoes
itself and the rotation is reversible.

A full turn visits the $n$ pairs in order, so $T=V^n$. For every
visit cycle of length $L$, use $g=\gcd(n,L)$ turn cycles of length
$L/g$. This is the [stride rule](THREE-TWOS.md#count-only-complete-turns).

Assume $n\ge7$ until the final section. Positions run from 1 to $n$
in the current queue. Let $E_{i,j}$ have just positions $i,j$ high.

## Zero or one high choice

**Minimum zero.** Take a ring of five ones followed by $n$ zeros.
Show $n$ consecutive bits and hide the five behind the leading bit.
As in the [ring proof](FOUR-TWOS.md#three-rotating-rings), a visit
slides the visible window one place. If the leading bit is 1, the
bit five places behind it is 0. For a leading 0, any overlap of the
hidden part with the run of ones includes the first hidden place.
The next five emitted bits determine the hidden part. There is one
visit cycle of length $n+5$, since the ring has only one run of ones.

**Minimum one.** With a single 1 at position 3 through $n-1$, the
[first rotation](ROTATIONS.md#family-1-one-upper-choice) subtracts
three on a circle of size $n-3$. Put $h=\gcd(n-3,3)$. Its $h$ visit
cycles each have length $S/h$, where

$$
S=(n-3)(n+4)+6=n^2+n-6.
$$

## Two adjacent high choices

Follow $E_{j,j+1}$ for $3\le j\le n-3$.

- For $j=3$, the first two zeros rise and the next two ones fall.
  Four visits give $E_{n-3,n-2}$.
- For $j\ge4$, the first three zeros rise. The pair releases two
  twos, spent at $j+2,j+3$. After $n$ visits the ones are at
  $1,2,3,j+2,j+3$. Lower the first three to get $E_{j-1,j}$.

The weight stays above two between the indicated words. The first
jump takes us to the last pair in the list, and each longer step
takes us back one place. This gives one visit cycle of length

$$
D=4+(n-6)(n+3)=n^2-3n-14.
$$

## Two separated high choices

Assume $n\ge7$. Follow the words $E_{i,j}$ whose only ones are at
positions $3\le i<j\le n-1$, with $j-i\ge2$. We wait for the next
word meeting these same conditions. A word with a 1 at position 2
is deliberately left out, even when its weight is two.

Put $q=n-5$. Encode a word by **two marks on a circle of $q$ places**,
allowing both marks to occupy the same place. The labels are

$$
x=i-3,\qquad y=j-5,\qquad 0\le x\le y<q.
$$

Every such multiset gives one word by adding 3 to the smaller label
and 5 to the larger. Equal labels give high choices two apart.

**At each return subtract two from each label modulo $q$ and sort.**
The cost is $n+3$ visits, plus two for each label below 2. Count both
marks if they coincide.

### Why the return rule works

First stop at the next word of weight two, temporarily allowing position
2. The table shows the positions of the ones after one turn, and then
the next word with just two ones.

| Start | Ones after $n$ visits | Next word of weight two | Visits from start |
| --- | --- | --- | ---: |
| $i\ge4$ | $1,2,3,i+1,j+1$ | $E_{i-2,j-2}$ | $n+3$ |
| $i=3$, $j\ge6$ | $1,2,4,5,j+1$ | $E_{j-4,n-2}$ | $n+5$ |
| $i=3$, $j=5$ | $1,2,4,6,7$ | $E_{n-4,n-2}$ | $n+7$ |

In the first row the three free twos are spent immediately. Each
original 1 then pays for a rise at the next position. In the second
row the release at position 3 leaves two twos available for positions
4 and 5. The release at $j$ pays for position $j+1$. In the last
row the release at 5 leaves two twos for 6 and 7.

Now process the leading bits of the new word. In the first row lower
three ones. In the second, lower two ones, raise a zero and lower two
more ones. In the last row the leading seven bits are `1101011`. Each
1 falls and both zeros rise. In every case the visible weight stays
above two until the stated endpoint.

Whenever the first index is now 2, the next two visits take
$E_{2,z}$ to $E_{z-2,n-1}$. A zero rises and the 1 in position 2
falls. Repeat this shortcut if the first index is still 2.

For $i\ge5$ both labels simply decrease by two. For $i=4$ the first
label is 1. One shortcut wraps it to $q-1$, and a second wraps the
other label too if $j=6$. For $i=3$ the first label is 0. The second
and third rows already wrap it to $q-2$. If $j=6$, one shortcut
wraps the other label to $q-1$. If $j=5$, both labels were 0 and
the third row already wraps both. This gives exactly the stated
cost and the first return in every case.

### Count the cycles

Over a multiset rotation cycle of length $p$, the labels decrease by
four per step before wrapping. Each wrap adds $q$ to the sum. Since
the final sum equals the initial one, there are $4p/q$ wraps, and the
visit period is

$$
p(n+3)+\frac{8p}{q}=\frac{pM}{q},
\qquad M=n^2-2n-7.
$$

A single mark has period $q/\gcd(q,2)$. Two marks have that same
period unless they exchange places earlier. An exchange requires
opposite marks and a shift by half a revolution, possible exactly
when $4$ divides $q$. In that case $q/2$ opposite pairs have period
$q/4$. Dividing the $q(q+1)/2$ multisets by their respective periods
gives the following visit cycles.

| Condition | Visit cycles |
| --- | --- |
| $q$ odd | $(q+1)/2$ cycles of length $M$ |
| $q\equiv2\pmod4$ | $q+1$ cycles of length $M/2$ |
| $4\mid q$ | $q$ cycles of length $M/2$ and two of length $M/4$ |

This family accounts for $(q+1)M/2$ starts. At $n=7$ the circle has
just two places. Both marks always wrap and each multiset returns
to itself, giving three visit cycles of length 14.

## A pair beside a single high choice

For $n\ge7$, consider words of minimum weight three with a pair of
consecutive ones and a separate 1. Number the positions from 1 to $n$.
Write a word by its set of occupied positions. Use these two sets of
checkpoints for the single visit $V$.

$$
\begin{aligned}
A(i,j)&=\{i,i+1,j\}, &3\le i\le n-5,\quad i+3\le j\le n-1,\\
B(a,k)&=\{a,k,k+1\}, &5\le k\le n-3,\quad 2\le a\le k-2.
\end{aligned}
$$

Both sets have two free twos. The gap separates the lone choice from
the pair, so we can read the type and both indices from the word.

**From $A$ to $B$.** The first two zeros rise. Every further zero
before position $i$ is blocked. The consecutive ones then fall, leaving

$$
V^{i+1}A(i,j)=B(j-i-1,n-i).
$$

The lone choice is now at $a=j-i-1$ and the two emitted ones are at
$k=n-i$ and $k+1$. Even at $j=n-1$ there is an empty place between
the lone choice and the pair, since $a\le k-2$. Every intermediate
word has weight four or five.

**From $B$ to $A$.** There are two cases.

- If $a=2$, the first zero rises and the 1 beside it falls. After two
  visits we have $A(k-2,n-1)$. The bound $k\ge5$ gives $k-2\ge3$,
  and $k\le n-3$ gives $k-2\le n-5$.
- If $a\ge3$, the first two zeros rise. The lone 1 releases a two at
  visit $a$ and the zero at $a+1$ spends it. Even when $a=k-2$, this
  happens before the pair falls at visits $k,k+1$. The three emitted
  ones were at visits $1,2,a+1$, so after $k+1$ visits the word is
  $A(n-k,n-k+a)$. Its last index lies between $n-k+3$ and $n-2$.

Again the intermediate weights exceed three. Thus these are first
returns to weight three, and every cycle described here alternates
between $A$ and $B$ at those returns. The excluded endpoint
$A(n-4,n-1)$ would lead to $B(2,4)$, then to $\{2,3,n-1\}$. Its
initial `011` takes the weight down to two in three more visits.
This explains why that apparent extra row cannot be included.

Combining the two legs gives the next $A$ checkpoint.

| Condition | Next checkpoint | Visits |
| --- | --- | ---: |
| $j>i+3$ | $A(i,j-1)$ | $n+2$ |
| $j=i+3$ | $A(n-2-i,n-1)$ | $i+3$ |

Starting at $j=n-1$ and following a complete row $i$ takes
$(n-i-4)(n+2)+i+3$ visits. The last step switches rows by the
involution $i\mapsto n-2-i$, which exchanges the endpoints 3 and
$n-5$. Two distinct rows paired this way take

$$
P=(n-6)(n+2)+n+4=n^2-3n-8
$$

visits together. Each row is traversed just once before returning to
the original checkpoint. Different row pairs cannot meet, since $V$
is a permutation and their $A$ checkpoints are disjoint. The only
possible coincidence of the two row indices is $i=(n-2)/2$ for even
$n$. That row takes $P/2$ visits on its own.

There are $n-7$ rows, giving $\lfloor(n-7)/2\rfloor$ cycles of
length $P$ and, for even $n$, one of length $P/2$. They cover
$(n-7)P/2$ words. With seven positions the section is empty.
At eight positions the only row is fixed and the entire circuit of
checkpoints is

$$
A(3,6)\xrightarrow{4}B(2,5)\xrightarrow{2}A(3,7)
\xrightarrow{4}B(3,5)\xrightarrow{6}A(3,6).
$$

Its 16 visits give eight two-turn cycles. This family stays separate
from cycles that reach weight two, from cycles whose minimum is higher
than three, and from those whose weight-three words have no adjacent
ones.

## Three separated high choices

Apply the [second rotation](ROTATIONS.md#family-2-separated-upper-choices)
to $r=3$ high choices. Its labels are three distinct places on a circle
of size $m=n-4$. There are $\binom m3$ subsets. A complete rotation
takes

$$
H=m(n+2)-3n=n^2-5n-8
$$

visits. A nonidentity rotation preserving three marks must cycle all
three, so a shorter period occurs only for equally spaced marks.
If $3\mid m$, set aside their $m/3$ subsets. Together they give one
visit cycle of length $H/3$. Every $m$ remaining subsets give one
visit cycle of length $H$. The total number of starts in this family is

$$
G=(n+2)\binom{n-4}{3}-n\binom{n-5}{2}.
$$

At $n=7$ the only subset takes all three places and returns in two visits.

## Four high choices at the minimum

Put five isolated ones on $u=n+1$ numbered circular places. Hide just
one bit. As in the [three-twos proof](THREE-TWOS.md#three-separated-ones),
its value is the number of free twos, and each visit slides the window
by one. All visible words have weight four or five. Mark one of the
five ones, choose its position and split the $u-5$ zeros into five
positive gaps. Forgetting the mark gives

$$
A=\frac{n+1}{5}\binom{n-5}{4}
$$

starts, zero for $n=7,8$. A repeated block must repeat a number of times
dividing five. Thus when $u\ge10$ and $5\mid u$, there is one shorter
cycle of length $u/5$ from equally spaced ones. Remove those $u/5$
starts. All others have visit period $u$.

## Why the seven families exhaust the words

Different minima separate whole visit cycles. At either shared minimum
of two or three, the first-return arguments also determine adjacency
at **every** occurrence of that minimum. In the two-mark calculation
the extra words with a high choice in position 2 still have separated
ones. Within each family we counted distinct rotations or first-return
circuits. Since $V$ is a permutation, two such circuits cannot merge.

Adding the seven counts, using $q=n-5$ in the two-mark family, gives

$$
(n+5)+S+D+\frac{(n-4)M}{2}+\frac{(n-7)P}{2}+G+A
=\sum_{j=0}^5\binom nj.
$$

One quick way to check the identity is to expand the binomial terms
as polynomials. Both sides have degree at most five and agree at
$n=7,8,9,10,11,12$, with values $120,219,382,638,1024,1586$.
The right side counts every legal word by its weight, completing the proof.

## Five and six pairs

At **five pairs**, a turn complements every bit. Each of the 32
words has turn period two. The visit period divides ten and does
not divide five. Only the two alternating words return in two
visits, so there is one visit cycle of length two and three of length ten.

At **six pairs**, there are 63 words. Only the word with first bit
zero and five ones after it can block a rise. It lies on the
11-visit cycle through the empty word, on the ring of five ones and
six zeros. On every other cycle a turn complements the word. Hence
there is one 11-turn cycle and 26 two-turn cycles.

On those latter cycles the visit period divides 12 and does not
divide six, leaving four or twelve. A word returning in four visits
has its first two bits $x,y$ repeated at the end. The middle bits
must be their complements because a turn of six visits complements
the word. All four words of this form indeed return in four visits.
They make one cycle, leaving four visit cycles of length twelve.

## Checks and scope

- [FiveExamples.lean](lean/FiveExamples.lean) proves the complement
  rule at full budget for all positive sizes. It checks the complete
  turn cycles for six and eight pairs at budget five.
- [TenExample.lean](lean/TenExample.lean) checks all 24 turn cycles
  in the opening table. It verifies that they close and together
  visit every legal word exactly once.
- [cycle_spectrum.py](cycle_spectrum.py) calculates all seven counts
  and checks the predicted cycles against direct visits and turns.
- The [multiset proof](MULTISETS.md) extends the two-mark calculation
  to more marks and larger budgets. The [deletion rule](ELIMINATION.md)
  gives all periods and cycle counts for arbitrary budgets.

The general seven-family proof is written mathematics awaiting peer
review. It concerns a fixed list of pairs and makes no assumption
about how often pairs of primes occur.
