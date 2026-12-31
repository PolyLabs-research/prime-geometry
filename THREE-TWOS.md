# How does one more pair cut a wait from 38 turns to 13?

**Working note · 31 December 2026 · Disjoint pairs**

Take seven pairs of primes, each two apart. Choose the higher member
of the second pair and the lower member of every other pair. Keep two
spare twos.

| Pairs in visit order | Starting sum | First return |
| --- | --- | ---: |
| (11, 13), (17, 19), (29, 31), (41, 43), (59, 61), (71, 73), (101, 103) | 11 + 19 + 29 + 41 + 59 + 71 + 101 + 2 + 2 = 335 | 38 turns |
| The same seven, then (107, 109) | 335 + 107 = 442 | 13 turns |

On each visit, the higher prime comes down and releases a two. A lower
prime goes up if a two is free. Otherwise it stays put. A turn visits
all the pairs in order. The goal is to restore every choice. The sum
stays constant throughout each experiment.

Both examples have a **budget of three twos** when all choices are low.
The second pair has already spent one at the start. So why does adding
one more low pair bring us back so much sooner?

![The 38 words on the left are all reached at turn boundaries, taking jumps of seven. On the right, jumps of eight on 52 words reach every fourth word and close in 13 turns.](figures/visit-rings.svg)

The ring actually gets longer. What changes is how we travel around it.
For the seven-pair start we see every one of the 38 positions at the end
of some turn. For eight pairs we see only a quarter of the 52 positions.
A return after 13 turns takes 104 individual visits.

## The period of this start

For $n\ge3$ pairs let $E_j$ be the word whose only high choice is in
position $j$, counting from one. **The first return of $E_2$ takes**

$$
\boxed{\frac{n(n-1)-4}{\gcd(n,4)}\text{ turns}.}
$$

This is [proved in Lean](lean/Three.lean) as `singleton_period`, using
the same turn function as the [previous note](SHORT-RETURNS.md).
The numerator counts individual visits when we keep the next pair at
the front. The denominator tells us how many separate cycles a complete
turn makes out of that visit cycle.

### Read the next pair first

Write a 1 for a high prime and a 0 for a low one. For a single visit
$V$, remove the first bit and append its updated value. For instance,

$$
0100000\longrightarrow 1000001\longrightarrow 0000010.
$$

The first 0 goes up. The original 1 comes down. The high choice is now
in **position six in the queue**. The numbering follows the next visit.
Only at turn boundaries is it back in the original order. The turn
on the original words is $T=V^n$. A visit is reversible, since it first
toggles the leading bit when allowed, an involution, then rotates the word.

### Follow just the moments with one high choice

Start at $E_2$ and ignore all words until there is exactly one 1 again.
There are two possibilities.

| Where the 1 starts | Where it next stands alone | Visits |
| --- | --- | ---: |
| $2$ | $n-1$ | $2$ |
| $j$, with $3\le j\le n-1$ | $j-1$ | $n+2$ |

The first row follows the two visits just illustrated. For the second
row, the first two low choices spend the two free twos. Any subsequent
zeros are blocked until position $j$. There the original 1 releases
a two, and position $j+1$ uses it. After $n$ visits the ones are at
$1,2,j+1$. Lowering the first two leaves the single 1 at $j-1$.
At every intermediate step there were at least two ones, so no earlier
return to a single 1 was skipped.

For seven pairs the positions are

$$
2\xrightarrow{2}6\xrightarrow{9}5\xrightarrow{9}4
 \xrightarrow{9}3\xrightarrow{9}2.
$$

In general the circuit has one jump of two visits and $n-3$ stretches
of $n+2$ visits. Its **least visit period** is therefore

$$
L=2+(n-3)(n+2)=n(n-1)-4.
$$

At $n=3$ the first jump closes the circuit on its own.

### Count only complete turns

Every turn moves $n$ places round this circuit. A return after $k$ turns
requires $L$ to divide $nk$. The least such $k$ is $L/\gcd(n,L)$, and
there are $\gcd(n,L)$ different cycles of that length. Here $L+4$ is a
multiple of $n$, so $\gcd(n,L)=\gcd(n,4)$. This proves the formula.

| Pairs | Visit period | Turn cycles from this circuit | Turns per cycle |
| ---: | ---: | ---: | ---: |
| 5 | 16 | 1 | 16 |
| 6 | 26 | 2 | 13 |
| 7 | 38 | 1 | 38 |
| 8 | 52 | 4 | 13 |
| 9 | 68 | 1 | 68 |
| 10 | 86 | 2 | 43 |
| 11 | 106 | 1 | 106 |
| 12 | 128 | 4 | 32 |

The drop from seven to eight repeats every four pairs. From $4m-1$ to
$4m$ pairs, the visit period increases but the number of turn cycles
jumps from one to four. For $m\ge2$ the first return gets earlier.
As $m$ grows, the new period approaches a quarter of the previous one.

## All the remaining starts

There are $1+n+\binom n2+\binom n3$ legal words. The circuit just
proved accounts for $L$ of them. Two kinds of rotating ring cover the rest.

### Three separated ones

Take a ring of $q=n+1$ places with three ones, no two adjacent, including
across the join. Read $n$ places and hide one. Its bit counts the spare
twos. If the leading bit is 1, the hidden bit behind it is 0. If the
leading bit is 0, it goes up exactly when the hidden bit is 1. Hence
the next visit simply slides the window one place. The visible word
recovers the hidden bit from its weight.

The number of placements for $q\ge6$ is

$$
A=\frac{q}{3}\binom{q-4}{2}
  =\frac{(n+1)(n-3)(n-4)}{6}.
$$

Choose a position for a marked 1 and distribute $q-3$ zeros into three
positive gaps in clockwise order. Each placement is counted three times.
For $n=3,4$ there is no room and the polynomial gives zero as well.

A turn shifts the ring by one place backwards since $n=q-1$. The only
way a nontrivial rotation can preserve three marks is to cycle the three
marks, so they must be equally spaced. If $q\ge6$ is divisible by three,
there is **one cycle of length $q/3$**. Remove its $q/3$ words from $A$.
All remaining words form cycles of length $q$.

### Three consecutive ones

Use the ring `111` followed by $n$ zeros. Hide the three places behind
the visible word. A leading 1 has a 0 three places behind it. For a
leading 0, if any hidden place is 1 then the run of three ones reaches
the first hidden place. Again the next visit appends exactly the first
hidden bit. The next three visits recover the entire hidden part from
the visible word.

The unique run of ones gives a single visit cycle of $n+3$ words.
Thus there are **$\gcd(n,3)$ cycles of $(n+3)/\gcd(n,3)$ turns**.

### Why the list is complete

On the separated ring the smallest visible weight is two. On the ring
with one run it is zero. On the circuit through $E_2$ it is one. These
are properties of whole visit cycles, so the three families are disjoint.
Their sizes add up exactly.

$$
A+(n+3)+L=1+n+\binom n2+\binom n3.
$$

| Pairs | Separated ring periods | One run | Circuit through $E_2$ | Legal starts |
| --- | --- | --- | --- | ---: |
| 7 | 8, 8 | 10 | 38 | 64 |
| 8 | 3, 9, 9, 9 | 11 | 13, 13, 13, 13 | 93 |

The period of a particular start is different from the shortest period
available anywhere in the grid. For seven pairs the first return of
$E_2$ is 38, while other words return in eight turns.

## How to check it

- [Three.lean](lean/Three.lean) proves that a turn is $n$ visits, both
  first-return steps between single high choices, and the exact period
  of $E_2$. [Stride.lean](lean/Stride.lean) proves the general rule for
  sampling a cycle at regular intervals.
- [ThreeExamples.lean](lean/ThreeExamples.lean) verifies both complete
  finite rows in the last table, including family membership. The general
  counting proof for all starts above is a written argument.
- [cycle_spectrum.py](cycle_spectrum.py) compares the predicted cycle
  counts with the original turn simulator. [visit_figure.py](visit_figure.py)
  draws the actual visit cycles and marks where complete turns land.
- [Four spare twos](FOUR-TWOS.md) has five families and [five spare
  twos](FIVE-TWOS.md) has seven. The [rotation rules](ROTATIONS.md)
  and [multiset proof](MULTISETS.md) apply at larger budgets.

These are results about the fixed-order disjoint exchanges. They apply
to any labels with the prescribed gaps and imply no distribution law
for primes. The note has not been peer reviewed and makes no claim of priority.
