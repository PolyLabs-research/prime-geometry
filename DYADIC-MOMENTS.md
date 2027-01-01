# How many neighbouring intervals still need a bound?

Imagine comparing the growth of a staircase across two neighbouring
intervals. The intervals near the top cover many rows. Further down,
the intervals narrow. Can we group the comparisons in batches of 1, 2, 4, 8 and
so on, and control every batch by the same estimate?

**We can set aside most pairs in the signed sum.** At the square height
$16{,}384^2$, the [previous criterion](STRIP-PAIRS.md) kept 4,096 pairs.
The new one keeps 173. Lean also proves we can replace the LCM by sums
of logarithms of primes. The extra contributions from higher prime
powers and the staircase correction fit within the allowed error.

The bound on the remaining signed sum is **equivalent to the Riemann
hypothesis (RH)**. Proving that bound independently remains open.

![At m equal to 16,384 the first 173 pairs remain. In the finite scan the largest normalized early block starts at 2 in both series.](figures/dyadic-blocks.svg)

## What is one pair measuring?

The [staircase](STAIRCASE-RH.md) has one row for each upper square.
At height $k$ take the least common multiple of all the differences
$i^2-j^2$ with $0\le j$ and $j+2\le i\le k$. Write it as $R_k$, take
the empty LCM to be one, and measure the departure from the line by
$E(k)=\log R_k-3k$. All logarithms are natural.

For an integer $m\ge 2$, set $N=m^2$. For $1\le r\le\lfloor m/4\rfloor$, set

$$
a=\left\lfloor\frac{N}{4r+1}\right\rfloor,\quad
b=\left\lfloor\frac{N}{4r}\right\rfloor,\quad
c=\left\lfloor\frac{N}{4r-1}\right\rfloor.
$$

Write $D_r f=[f(b)-f(a)]-[f(c)-f(b)]$ and $P_r=D_r E$.
A positive value means the first interval gained more relative to the
line than the second. For example, at $m=16$, pair 2 compares rows
29–32 with rows 33–36. Pair 3 compares rows 20–21 with rows 22–23.
Their values are about $+11.478$ and $-6.999$.

## A shorter exact criterion

Keep the indices

$$
I_m=\{1\le r\le\lfloor m/4\rfloor:r\log^2 m<m\}.
$$

For any collection of retained indices $r\ge R\ge1$, disjointness of
the paired intervals and the [variation bound](analytic/PairTail.lean)
give

$$
\sum |P_r|\le 21\left\lfloor\frac{m^2}{4R-1}\right\rfloor
\le \frac{7m^2}{R}.
$$

If any indices remain outside $I_m$, take the smallest of them as $R$.
The whole omitted sum then costs at most $7m\log^2m$, even with absolute
values. By [the previous equivalence](analytic/PairTail.lean) and the
triangle inequality in both directions, [Lean proves](analytic/MomentCut.lean)

$$
\boxed{\mathrm{RH}\iff
\left|\sum_{r\in I_m}P_r\right|=O(m\log^2m).}
$$

For $m=16{,}384$ the cutoff $m/\log^2m$ is about $173.985$.
The number of retained pairs grows with $m$, while their fraction of the
previous list tends to zero.

## How much would suffice on each block?

Take $R=1,2,4,\ldots$. Let $J_{m,R}$ contain indices $R\le r<2R$
up to $\lfloor m/4\rfloor$. Call a block **early** if its first index
satisfies $R\log^2m<m$. Our weighted second moment on a block is

$$
B(m,R)=\sum_{r\in J_{m,R}}rP_r^2 .
$$

There are at most $R$ terms and each weight is at least $R$. Thus

$$
\left|\sum_{r\in J_{m,R}\cap I_m}P_r\right|^2
\le \left(\sum_{r\in J_{m,R}} |P_r|\right)^2
\le B(m,R).
$$

[Lean partitions the sum](analytic/MomentDyadic.lean) into at most
$3\log m$ blocks for $m\ge2$. **One constant** $C$ with
$B(m,R)\le C m^2\log^2 m$ on all early blocks would therefore prove RH.
[The weaker signed estimate](analytic/MomentCut.lean) of order
$m\log m$ on each intersection $J_{m,R}\cap I_m$ would also suffice.
These are sufficient conditions. Only the aggregate signed criterion
above is claimed equivalent to RH here.

The last early block can cross the cutoff. At $m=16{,}384$, the eight
early blocks start at 1 through 128 in powers of two. The last runs
from 128 to 255. The signed criterion uses only 128 through 173 from
that block. The figure measures the whole block.

## Which estimates follow from the geometry?

[The row lemma](analytic/StairJump.lean) proves directly for $k\ge2$ that

$$
R_k\mid R_{k-1}(2k)(2k-3).
$$

Factor a new difference as $uv=(k-j)(k+j)$. When both sides are at
least four, each can be paired with a side of matching parity, two or
three, in the preceding staircase. Their LCM already divides $R_{k-1}$
and their gcd divides $u+v=2k$. A side of length two uses the previous
square $(k-1)^2$ and the evenness of $k(k-1)$. A side of length three
leaves the factor $2k-3$. Lean checks heights two and three directly.

So $\log R_k-\log R_{k-1}\le 2\log(2k)$. For $2\le k\le m^2$ and
$m\ge4$ each centred increment has size at most $4\log m$. The
[rounded width](analytic/BandWidth.lean) satisfies

$$
r^2(c-a)\le r^2\left(\frac{2m^2}{16r^2-1}+1\right)\le m^2/5.
$$

Consequently $r^2|P_r|\le(4/5)m^2\log m$. Multiply the resulting
maximum bound on $r|P_r|$ by the absolute variation bound to get the
[unconditional estimate](analytic/MomentEdge.lean)

$$
\sum_{R\le r\le\lfloor m/4\rfloor}rP_r^2
\le\frac{28}{5}\frac{m^4\log m}{R^2}.
$$

This gives the desired block estimate with $C=448/5$ for
$R\ge m/(4\sqrt{\log m})$. It also bounds the **entire** tail starting
at $r\ge m/\log m$ by $(28/5)m^2\log^3m$. The signed criterion goes
further because it only needs the absolute variation on the discarded
tail. The width estimate alone falls short for small $R$.

## Can we remove the higher prime powers?

Yes, at both scales of the question. Write

$$
\theta(x)=\sum_{p\le x}\log p,\qquad
\psi(x)=\sum_{p^a\le x,\ a\ge1}\log p
$$

where $p$ ranges over primes. Replace $E(k)$ by
$T(k)=\theta(k)+\theta(2k)-3k$ and put $U_r=D_r T$. Now each interval
measures the log weight of primes in it and in its doubled copy, after
subtracting three times its length.

For example, with $a=28$ and $b=32$, the first interval counts 29 and 31.
Its doubled copy $(56,64]$ counts 59 and 61. For $b=32$ and $c=36$ the
second interval has no primes, and $(64,72]$ counts 67 and 71.
The two lengths are equal, so the linear terms cancel. This gives

$$
U_2=\log\left(\frac{29\cdot31\cdot59\cdot61}{67\cdot71}\right)
\approx 6.522\qquad (m=16).
$$

The [exact identity](analytic/StairError.lean) is $E=T+G-L$, with

$$
G(k)=(\psi-\theta)(k)+(\psi-\theta)(2k),\qquad
L(k)=\log\frac{\operatorname{lcm}(1,\ldots,k)\operatorname{lcm}(1,\ldots,2k)}{R_k}.
$$

The two corrections behave differently.

* **Higher powers.** $G$ is nonnegative and nondecreasing.
  [Mathlib's square-root estimate](analytic/PrimeGap.lean) gives
  $G(k)=O(\sqrt k)$. The intervals are disjoint, so their
  [total absolute contrast](analytic/GapVariation.lean) on one block
  is at most $G(\lfloor m^2/(4R-1)\rfloor)=O(m/\sqrt R)$.
  Since $r<2R$, the weighted sum of squares is $O(m^2)$.
* **The LCM correction.** Each endpoint costs at most $6\log^2 k$,
  hence [each pair costs](analytic/LossVariation.lean) at most
  $96\log^2m$. Its block has at most $R$ terms. The weighted sum of
  squares is $O(R^2\log^4m)=O(m^2)$ on early blocks.

[Lean proves](analytic/PrimeBlocks.lean) uniformly on those blocks that

$$
\sum_{r\in J_{m,R}}r(P_r-U_r)^2=O(m^2).
$$

Using $(x+y)^2\le 2x^2+2y^2$ in both directions proves that the
$O(m^2\log^2m)$ block estimate holds for $P$ **if and only if** it holds
for $U$. This concerns the existence of a uniform constant. The two
series can have different maxima.

For the signed criterion we can telescope $G$ **once** over all the
intervals. This costs $O(m)$. There are at most $m/\log^2m$ indices
in $I_m$, so all the $L$ corrections together also cost $O(m)$.
[The formal result](analytic/PrimeSigned.lean) is

$$
\sum_{r\in I_m}|P_r-U_r|=O(m),\qquad
\boxed{\mathrm{RH}\iff
\left|\sum_{r\in I_m}U_r\right|=O(m\log^2m).}
$$

## What does the finite scan show?

The scan covers every integer $4\le m\le16{,}384$. Each entry below
encloses the unique largest weighted block sum divided by $m^2\log^2 m$
among the indicated blocks. The maxima are for the finite sample only.

| Series | Blocks | Count | Maximizing $(m,R)$ | Enclosure |
|---|---|---:|---:|---:|
| Staircase | All | 180,241 | (11, 2) | [0.218493426, 0.218493470] |
| Staircase | Early | 112,621 | (16, 2) | [0.208578173, 0.208578212] |
| Primes | All | 180,241 | (14, 2) | [0.140831724, 0.140831748] |
| Primes | Early | 112,621 | (14, 2) | [0.140831724, 0.140831748] |

For $m=11$ the block starting at 2 contains just pair 2. For $m=16$ it
contains both pairs in the worked example. The normalized staircase
value there is $(2P_2^2+3P_3^2)/(16\log 16)^2$. The early flag tests
the **start** of each block. Each maximum in the [table by block
start](dyadic-blocks.csv) uses the same convention as the Lean theorem.

## Where could the proof fail?

The first block contains just one contrast. Its estimate would require

$$
|2T(\lfloor N/4\rfloor)-T(\lfloor N/5\rfloor)-T(\lfloor N/3\rfloor)|
=O(m\log m),\qquad N=m^2.
$$

There is no averaging over pair indices in this case.

A simple comparison shows why small steps and the correct leading slope
alone cannot give this. As a thought experiment use the curve
$3k+k^{3/4}$, with centred error $F(k)=k^{3/4}$. Its centred steps
are at most one. When $30$ divides $m$, the first contrast is exactly

$$
D_1 F=m^{3/2}\left(2\cdot4^{-3/4}-5^{-3/4}-3^{-3/4}\right).
$$

Strict convexity of $x^{-3/4}$ makes the coefficient negative. This
exceeds the proposed scale in magnitude for large $m$. The example is
a comparison curve and makes no claim about the actual prime counts.
A useful next test is to look for a relation between the two adjacent
prime sums at $r=1$ that uses more than their interval lengths. The
signed criterion also leaves room for cancellation between different
pairs if an individual bound proves too demanding.

[The first-pair investigation](FIRST-PAIR.md) finds a precise obstruction
to recovering the whole error from the equal-weight reading of a general
curve. Giving the lower interval double weight yields an RH criterion
using just one pair at each square. Lean also proves cancellation across
reciprocal scales for both choices of weight.

## Reproduce the results

[Build and audit the Lean package](analytic/README.md). The Lean proofs
use the stated conditional analytic inputs and do not depend on the scan.
For the numerical experiment, run these commands from the repository
root with GCC supporting 128-bit integers, about 1.1 GiB of working
memory and Python 3.10 or later.

```sh
g++ -std=c++17 -O3 -ftrapv dyadic_scan.cpp -o /tmp/dyadic-scan
/tmp/dyadic-scan > /tmp/moment-blocks.csv
python3 dyadic_checks.py /tmp/moment-blocks.csv
python3 dyadic_figure.py
```

[The scan](dyadic_scan.cpp) uses the [prime-exponent rules](PERIODS.md)
for the staircase. The second series inserts $\log p$ at $p$ and
$\lceil p/2\rceil$. For $x=2^k u$, $1\le u<2$, it encloses $\log x$
by integer arithmetic using twelve terms of the series for
$2\operatorname{atanh}((u-1)/(u+1))$ and an enclosure of $\log 2$.
Subtracting like prefixes cancels the uncertainty on shared rows.
Absolute values, squares and normalization all round outwards.

[The checker](dyadic_checks.py) verifies coverage, the series constants
and separation of every winning interval from the others. It also
compares both series with direct calculations through $m=32$ and
with independent floating-point sums through $m=2048$.
[The figure](dyadic_figure.py) uses the compact table.
