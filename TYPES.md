# Why three cost types fail at 2,993

At **2,992 twos**, start with the staircase of height 76. Spend
the remaining 66 on 39 extra ones, six extra twos and one extra
fifteen. These three sizes give the full power of three in the period.

Now add **one more two** to the budget. Turning the fifteen into
a sixteen keeps the three important offsets exactly where they
were. But the step just before the first offset changes from 121
to 123. This lets the divisor save another factor of three, so the
period loses it. A unit raise avoids that change. It costs the same
as a unit repeat and counts as a fourth type.

![The left step at position 61 changes from 121 to 123 under a larger repeat. A unit raise leaves the step at 121.](figures/types.svg)

Could a completely different choice of three types do better?
**No.** The arithmetic forces every way of getting the twelfth
power of three to spend exactly 66 on repeats of at least three
different sizes. The rest must go on raises.

Write $U$ for the least common multiple of the divisor periods of
all candidates with the largest number of distinct sizes. Write
$U_m$ for the same calculation keeping only those built with at
most $m$ different [cost types](SPARSE.md). Different candidates
can supply different prime powers.

| Budget | Comparison | Evidence |
|---|---|---|
| 1 through 2,992 | $U_3=U$ | Finite verification and the bounds below |
| 2,993 through 3,002 | $U_3=U/3$, $U_4=U$ | Written proof at three, finite verification at the other primes |

The [four-type construction](FOUR.md) extends $U_4=U$ to every
budget. The [period of the winning formula](RANGE.md) is a separate
question.

## 1. How a triple gives a power

Write $b=k(k+1)/2+r$, $0\le r\le k$. A list $h$ of raises and a
list $v$ of repeats have total cost $r$. A raise of cost $a$
increases the first $a$ sizes by one. A repeat of cost $d$ adds
one more part of size $d$. Each list counts each size once,
regardless of multiplicity.

The [offsets](CORE.md) at positions $0\le i\le k$ and the step
from $j$ to $j+1$ satisfy

$$
\begin{aligned}
x_i &= k^2-i^2+\sum_{a\in h,\ a>i}(2a-1)
                   +2\sum_{d\in v}\min(d,k-i),\\
g_j &=1+\#\{a\in h:a=j+1\},\qquad
c_j=2j+1+2\#\{d\in v:d\ge k-j\},\\
x_j-x_{j+1}&=g_jc_j.
\end{aligned}
$$

For a prime $p$ put $K=k^2+2r$, $F=\lfloor\log_p K\rfloor$ and
$P=p^F$. Let $\nu$ count factors of $p$. The saving $A_i$ is the
largest $\nu(c)$ on the one or two steps touching $i$. Against a
step $j$ away from $i$, form the score

$$
T=\nu(|x_i-x_j|)+\nu(|x_i-x_{j+1}|)-\nu(g_j)-A_i.
$$

The [local period rule](HALF.md#2-the-exact-extra-exponent-at-one-prime)
says that an exponent $e>F$ needs some score at least $e$. Conversely
a score at least $e$ suffices when $e\ge F+2$. The borderline
$F+1$ needs an additional check. Here both scores of interest are
comfortably above the borderline.

## 2. Why every score of twelve costs four types

Take $k=76$, $67\le r\le76$ and $p=3$. The staircase costs
$76\cdot77/2=2926$. We have $F=7$, $P=2187$ and
$K\le5928$. Each distance contributes at most seven factors. If both
distances are divisible by a power of three, so is their
difference $g_jc_j$. Each extra copy at the step adds two
and each raise at that step adds $2j+1$ at cost $j+1$.
A step is at most $2k-1+2r\le303$, so the smaller of the two
contributions is at most five.

Thus **twelve is the ceiling**. Equality requires contributions
seven and five, with $3\nmid g_j$ and $A_i=0$. Hence $3^5=243$
divides $c_j$, forcing $c_j=243$ and $g_j=1$. If $t$ repeats
reach the step, $j+t=121$ and $t(76-j)\le76$. Since $t\ge46$,
this forces $j=75$ and $t=46$. All repeats reach this last step.

The two endpoints are 243 and 0. A distance divisible by 2,187
puts $x_i$ at one of four values. Since $x_i\ge5776-i^2$,
$i\ge35$. The repeats already cost at least 46, so at most 30
is available for raises and none reaches $i$. It follows that

$$
x_i+i^2 = 5776+2\sum_{d\in v}\min(d,76-i)
\quad\text{is even and lies in }[5868,5928].
$$

| $x_i$ | Range for $i^2$ | Only square | Parity of $x_i+i^2$ |
|---:|---:|---:|---|
| 2,187 | 3,681–3,741 | $61^2$ | even |
| 2,430 | 3,438–3,498 | $59^2$ | odd |
| 4,374 | 1,494–1,554 | $39^2$ | odd |
| 4,617 | 1,251–1,311 | $36^2$ | odd |

So $i=61$ and $\sum\min(d,15)=66$. Each of the 46 repeats
uses at least one. Just 20 units remain, so at most one reaches
15. Now apply $A_{61}=0$ to the two neighbours.

* $c_{61}=123+2\#\{d\ge15\}$ forces exactly one to reach 15.
* $c_{60}=121+2\#\{d\ge16\}$ forces that one to stop at 15.

Thus the actual repeat cost is 66. The other 45 repeats sum to
51 and cannot all be equal. Together with the fifteen they use
at least three distinct sizes. Since $r>66$, a raise is compulsory.

## 3. Both bounds are attained

Use 39 ones and six twos as repeats, together with one more
repeat of size $d$. Spend any remaining cost on unit raises.

| $d$ | Unit raises | $(c_{60},c_{61})$ | Types | Score |
|---:|---:|---:|---:|---:|
| 15 | $r-66$ | $(121,125)$ | 4 | 12 |
| $r-51$ | 0 | $(123,125)$ | 3 | 11 |

In both cases the triple is $(2187,243,0)$. The distances are
$2187=3^7$ and $1944=8\cdot3^5$. The second row loses one to
$123=3\cdot41$. This proves the exact exponents at three
throughout the ten budgets, independently of any search. At
$r=66$ the first row already works with three types.

Here is a direct check at 2,993, using the original divisor gcd.
The widths are $2187+3^t$ for $t=10,11,12$. The last two differ
by $2\cdot3^{11}$.

| Number of types | $\nu_3$ at 61,236 | At 179,334 | At 533,628 |
|---:|---:|---:|---:|
| 4 | 80 | 81 | 82 |
| 3 | 43 | 44 | 44 |

The first row changes on the last shift. The proof in section 2
rules out such a change for **every** three-type list.

## 4. Why this is the first loss

[three_types.py](three_types.py) checks all heights through 76.
This part uses finite computation. No conclusion depends on a
failed search for a witness.

1. Surpluses below six cannot use four types. At $p>k$ we have
   $F=1$ for $p\le K$. If $p$ divides a size gap, the only
   possibility is $p=k+1$ with all unit raises. Otherwise a
   positive exponent needs a nonadjacent pair equal modulo $p$.
   [Balancing the distance](HALF.md#1-preserving-a-distance)
   uses at most two consecutive costs and one filler type. The
   repeated residue leaves another residue empty, so the power
   $p$ survives. Excess requires $p\mid c_j$, hence $p\le4k-1$.
   At two there is no excess.
2. For each odd prime through $4k-1$, try targets $2F$ down to
   $F+1$. The [distance and cost bounds](CUTOFF.md#4-verifying-that-44404-is-the-first-loss)
   in `distances` and `shapes` include every potentially lost
   score. Step zero could only work with one repeat of size $k$,
   already retained. If $i=0,j=k-1$ and a repeat reaches the
   step, every cost contributes and there can be no slack.
3. At the highest remaining possible score, seek **one** actual
   three-type witness at that budget. Compare the divisor
   exponents at two widths differing by a nonzero multiple of
   $p^{T-1}$. This checks even the borderline case. The search
   finds 85,014 witnesses and flags just the ten cases proved
   above. A retained step-zero witness needs no replacement.
4. When there is no possible lost excess and $p\le k$, test
   simple lists for exponent $F$. There are 6,903 successes.
   The only six missing powers are 2,048 at height 46 with
   $6\le r\le11$. No list has that distance. Indeed
   $2048=j^2-i^2+C$, $0\le C\le22$ forces $j=46$ since
   $45^2+22=2047$. Then $i=9$ and $C=13$. Repeats contribute
   even amounts and a contributing raise adds at least 19.
   The true ceiling is therefore 1,024 by the local rule at
   two. Unit repeats achieve it.

This proves the comparison in the table for every prime.

## Replay

~~~sh
python3 three_types.py
python3 types_figure.py
cd lean
lake build
lake env leanchecker --fresh ThreeTypes
~~~

[ThreeTypes.lean](lean/ThreeTypes.lean) proves the score bound and
the forced geometry and type count for **arbitrary lists** in the
ten budgets. It checks the two explicit lists at 2,993. The local
period rule, the finite search and the arguments about other
primes are outside that formalization.
