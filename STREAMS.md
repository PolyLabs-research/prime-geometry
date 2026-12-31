# Why the deletion and spacing rule is reversible

This is the proof behind the [period calculation](ELIMINATION.md).
The key is to write down the bit removed at each **visit**. A whole
cycle becomes a periodic stream. We can then tell which pairs were
removed, where they belonged and how much time each one contributed.

The [formal proof](lean/README.md#the-general-counting-theorem) uses
finite queues. A surviving bit gives a place to cut the stream, and a
blocked visit gives a cut where the inverse is unique. This avoids
having to choose an origin for a doubly infinite stream.

## A cycle as a stream

Fix $n\ge1$ disjoint pairs and a budget $0\le b\le n$. Write $x_t$
for the bit about to be visited. At visit $t$ the visible queue is
$x_t,\ldots,x_{t+n-1}$ and the free supply is

$$
f_t=b-\sum_{i=t}^{t+n-1} x_i.
$$

A 1 emits 0 and releases a two. A 0 emits 1 and spends a two if
possible. Otherwise it emits 0, a **block**. The emitted bit is
$x_{t+n}$. Each visit permutes the legal words, being an involution
on the front bit followed by rotation. Thus we may extend $x$ in
both directions. A visit cycle corresponds exactly to a periodic
stream obeying the rule, considered up to translation. The least
period of the stream is the least visit period, since a queue is its
length-$n$ window and the future is determined by that window.

We deal here with cycles containing a block. If $b=0$ the stream is
all zeros. Otherwise a block requires $n>b$, so $n\ge2$.

## Two ways to mark the same stream

Every input pair of bits 10 emits 01 and restores the supply. Conversely
an output 01 requires input 10. Its first 0 cannot have come from a
block, since then the next input could not emit a 1. Hence a 10 at
time $t$ is equivalent to a 01 at time $t+n$. This is the local
[Lean lemma](lean/Elimination.lean) `visit_pair_iff`.

Delete every 10 simultaneously. A blocked zero survives, since a
preceding 1 would have supplied a two. Thus the remaining bits can
be indexed in both directions. Call them $y_j$. Write the stream
as consecutive groups

$$
(10)^{a_j}\,y_j
$$

starting at times $t_j$. If $u=y_{j-1}$ and $v=y_j$, define

$$
m_j=a_j-[u=1,\ v=0].
$$

Here brackets are 1 for a true condition and 0 otherwise. Each
$m_j$ is nonnegative. Whenever $u,v$ are 10, at least one deleted
pair had to separate them or they would not have survived.
Conversely these mandatory pairs are sufficient. Inserting the
prescribed pairs between the survivors creates exactly the specified
10s, since a nonempty insertion starts with 1 and ends with 0.

Now mark 01 instead. The very same stream has groups

$$
(01)^{d_j}\,y_j,\qquad
s_j=t_j-1+2y_{j-1},\qquad
d_j=a_j+y_j-y_{j-1}=m_j+[u=0,\ v=1]
$$

starting at $s_j$. The four possible joins give the following table.

| $uv$ | Start relative to $t_j$ | Group from $s_j$ through $s_{j+1}-1$ |
| --- | ---: | --- |
| 00 | $-1$ | $(01)^{a_j}0$ |
| 01 | $-1$ | $(01)^{a_j+1}1$ |
| 10 | $+1$ | $(01)^{a_j-1}0$ |
| 11 | $+1$ | $(01)^{a_j}1$ |

For example, when $u=0$ we start on that preceding zero. When $v=1$
we include one symbol past $v$, necessarily a 1 because $v$ survived
10 deletion. This also covers $a_j=0$ wherever it is allowed.
As before, all occurrences of the marked pair lie inside the groups.

## How far apart are the two descriptions?

Translation by $n$ matches the marked 10s exactly to the marked 01s.
It also matches the survivors in order, so for one integer $h$ and
all $j$,

$$
t_j+n=s_{j+h},\qquad a_j=d_{j+h}.
$$

Indeed, each group consists of all marked pairs since the preceding
survivor, followed by the next survivor. Since $s_i\le t_i+1$ and
$n\ge2$, we have $h\ge1$. The change in starting times gives

$$
n=h-1+2H,\qquad
H=\sum_{i=j}^{j+h-1}a_i+y_{j+h-1}.
\tag{1}
$$

In particular $H$ is independent of $j$. The number of ones in the
window starting at $t_j$ is

$$
H+\sum_{i=j}^{j+h-1}y_i.
\tag{2}
$$

To check (2), first end just before $t_{j+h}$. If $y_{j+h-1}=0$,
end one place earlier, omitting a zero. If it is 1, include the
first symbol of the next group, necessarily a 1.

The pairs before $y_j$ have no net effect on the supply. By (2) the
supply when $y_j$ is visited is exactly the one for a queue of
length $h$ and budget $b-H$ on $y$. Its output is $y_{j+h}$ by the
matching of groups. This proves that $y$ is a legal shorter walk.
A blocked visit survives and remains blocked. A positive original
budget implies at least one 1 in the stream, and there is a zero,
so some $a_i>0$. Consequently $H\ge1$.

Apply the local 10 to 01 identity to this shorter walk. It gives

$$
[y_{j-1}=1,\ y_j=0]=[y_{j+h-1}=0,\ y_{j+h}=1].
$$

Subtract these equal mandatory contributions from $a_j=d_{j+h}$
to get the main spacing rule

$$
\boxed{m_{j+h}=m_j.}
$$

Thus the extra counts repeat every $h$ surviving bits. Their
least period may be shorter.

## Reading a single finite word

Start at a blocked zero. Number that survivor $y_0$ and place its
time at zero. The shorter walk is blocked there too, so
$y_{-1}=y_0=y_h=0$. The previous survivor must be zero because a 1
would have released a two. We have $t_0=-2a_0$, and
$a_h=a_0+y_{h-1}$ by the spacing rule. Therefore survivor $y_h$
occurs at time

$$
t_h+2a_h=t_0+n+1-2y_{h-1}+2a_h=n+1.
$$

It follows that the input word with **one appended zero**, namely
$x_0,\ldots,x_n$, reads exactly

$$
y_0(10)^{a_1}y_1\cdots (10)^{a_{h-1}}y_{h-1}(10)^{a_h}.
$$

It contains $H$ deleted pairs by (1), since $a_h-a_0=y_{h-1}$.
The remaining word is the shorter blocked word of length
$h=n+1-2H$. The gaps after its bits give $m_1,\ldots,m_h$, using
$y_h=0$ as the right neighbour in the last gap.

Let $H'$ be the number of deletions in the next pass, zero at
budget zero. It is the number of 10s in $y_0,\ldots,y_h$, so

$$
\sum_{j=1}^h m_j=H-H'.
\tag{3}
$$

This proves that successive deletion counts decrease weakly.
Their sum is $b$, as each pass lowers the budget by its count.

## Every spacing pattern works

Conversely take a shorter blocked walk $y$ of length $h$, budget
$b'$ and deletion count $H'$. Choose **any** sequence of nonnegative
integers $m_j$ repeating every $h$ places with sum $M$ per repeat.
Set $H=M+H'>0$, $b=b'+H$, $n=h-1+2H$. Use

$$
a_j=m_j+[y_{j-1}=1,\ y_j=0]
$$

to build $x$ out of the 10 groups. The 01 description above still
applies. The shorter walk's local rule implies $a_j=d_{j+h}$.
Hence $s_{j+h}-t_j$ is constant by comparing successive differences.
At a blocked zero of $y$ the argument of (3) gives
$\sum_{i=0}^{h-1}a_i+y_{h-1}=M+H'$, so this constant is $n$.

The window calculation (2) now gives the shorter supply at each
group start. The inserted pairs emit 01s with no change in supply,
and the survivor emits $y_{j+h}$. These are exactly the symbols $n$
places ahead. All intermediate supplies are legal, since each inserted
1 releases a two and its following 0 spends it. A blocked zero of $y$
is still blocked. This proves existence, and deleting again recovers
$y$ and $m$. The only choice of origin is the common numbering of the
survivors. Thus **expanded visit cycles correspond bijectively to
pairs of streams $(y,m)$ up to simultaneous translation**.

## Least periods and multiplicities

Suppose $y$ has least period $L$ and $R$ occurrences of 10 per period,
including across the join. Let $m$ have least period $d$. Any translation
restoring $x$ preserves the 10 deletion marks and hence the survivors.
It advances both $y$ and $m$ by the same number of positions. Conversely
a common period restores every group. The first positive common period
is $P=\operatorname{lcm}(L,d)$, which lifts to the first positive
period of $x$ because all groups have positive length.

In $P$ groups there are $PR/L$ mandatory and $PM/h$ extra pairs.
Calling their sum $I$, the lifted period is $P+2I$ and it has exactly
$I$ occurrences of 10. For a given shorter cycle there are $L$ indexed
choices of origin on $y$. If $N_d$ distinct indexed patterns have least
period $d$, the $L N_d$ choices split into classes of size $P$ under
common translation. Thus this step produces exactly $L N_d/P$ lifted
cycles. No extra division by the lifted length is needed.

In Lean, [`same_cycle`](lean/Lift.lean) proves the correspondence under
common translation, and [`restore_count`](lean/Counting.lean) proves
the count for one layer. [`visit_multiplicity`](lean/Spectrum.lean)
gives the representatives, their exact visit periods and their descent
counts after any number of layers.

## Why these are the earlier partitions

At a blocked zero the free supply is zero. The [probe](PARTITIONS.md)
therefore enters the word empty at every capacity, and its pickup
total is simply the count $C_k$ on the bits. Appending a zero cannot
increase that count. The [Lean proof](lean/Elimination.lean)
`scan_erase_append` establishes

$$
C_{k+1}(w)=H+C_k(y)
$$

for every word $w$ when $y$ is obtained by one pass on $w$ with
a zero appended. To see the mechanism, compare the larger probe on
the original string and the smaller one on the survivors. After each
deleted pair or retained bit, the smaller load is the larger load
capped at $k$. A deleted pair makes exactly one drop and restores
this relation. A retained 1 preserves the relation by saturation.
A retained 0 sees equal loads because an excess unit could only follow
a retained 1, and then the 10 would have been deleted. Final loads
agree because the extended string ends in zero. Counts of pickups
therefore differ by the number of extra drops, exactly $H$.

Iterating this identity gives successive column heights equal to
our deletion counts. In the range $n\ge2b-1$ these are exactly the
[conserved partition](PARTITIONS.md) columns. For smaller $n$ the
deletion proof defines the same type of label on blocked cycles
without needing a global closed-probe assumption.

Each step also raises the maximum free supply by exactly one on
reconstruction. If $y$ contains a 1, a maximum immediately following
an increase is followed by a 0, so a mandatory pair is inserted there.
For all-zero $y$ there is at least one extra pair. No inserted pair
can raise the maximum by more than one. Starting from zero, this
identifies the largest part with the maximum supply on a blocked cycle.
