# The geometry of prime sums

[**Read the interactive note at PolyLabs Research**](https://polylabs-research.net/prime-geometry) · [Proofs](THEORY.md) · [Python verifier](check.py)

Write **161** as 11 + 17 + 29 + 41 + 59 + 2 + 2. Trade 11 and a 2 for 13, then 17 and the other 2 for 19. Now there’s no 2 left to turn 29 into 31. Can you get every starting term back after two turns?

[![Two walks through five pairs. At 161 no start returns after two turns. At 163 the choices 10101 and 01010 return.](figures/two-turns.svg)](https://polylabs-research.net/prime-geometry#walk)

A turn visits **(11, 13), (17, 19), (29, 31), (41, 43), (59, 61)** in order. Choose one member of each pair. A lower member (`0`) goes up if a 2 is available. An upper member (`1`) comes down and releases a 2. Each successful exchange follows an edge of a five-dimensional cube.

At 161, we can afford at most two upper choices. That leaves 1 + 5 + 10 = 16 corners. At **163**, a third 2 opens another ten corners. Exactly two starts now return, alternating between heights two and three. [Try both walks →](https://polylabs-research.net/prime-geometry#walk)

## The two-turn rule

Take **n** disjoint pairs two apart and **b** spare twos when all choices are low, with 1 ≤ b ≤ n. Visit each pair once per turn, repeating the same order.

**A two-turn return is possible exactly when 2b > n.** Returning in two turns requires every visit to succeed. If the first turn reaches height *h*, the second reaches *n − h* at the same step. Both must fit at or below the limit, so the path has to stay between *n − b* and *b*. [Read the proof](THEORY.md#the-two-turn-criterion).

## Can the same five primes have two different return times?

Keep **5 + 11 + 31 + 41 + 73 = 161**. This example uses a different set of pairs from the walk above. Pair 5 with 3 or with 7. Keep the other four pairs and the visit order fixed.

[![Choosing 5 from (3,5) gives an alternating ring with a two-turn return. Choosing the same 5 from (5,7) gives a six-turn return.](figures/partner-of-five.svg)](SHORT-RETURNS.md#same-primes-different-return-time)

The [partner-switch proof](SHORT-RETURNS.md#same-primes-different-return-time) covers any odd number of pairs $n\ge 3$ with an alternating start beginning high, no free twos and the same legal switch at an upper position. The first return changes from **2 to n + 1**. [See the Lean theorem](lean/Switch.lean).

## What happens on the third turn?

Back with the original five pairs at 161, start with **31** as the only upper prime. Following the exchanges gives
`00100 → 10010 → 01001 → 00100`. So there is a way back in three turns.
What happens to the other thirteen starts?

[![All 16 starts at 161, grouped by first return. Rotating two opposite marks takes three turns, two separated marks take six, and an adjacent pair takes seven.](figures/three-cycles.svg)](SHORT-RETURNS.md)

Read the five solid places clockwise from the top. A 1 in a dashed place is a spare two. Try rotating the first ring one place clockwise. The hidden 1 moves to the top, so the first pair switches from 11 to 13.

The [working note on short returns](SHORT-RETURNS.md) explains why **two spare twos always give ⌊n/2⌋ + 1 cycles** for $n\ge2$ pairs. It also gives a test for short returns with other budgets. For instance, seven pairs and three twos need at least eight turns, but eight pairs and three twos can return in just three.

## The 15 extra edges

At `11000`, raising the third pair is blocked. In the Geometry atlas, the same label describes a product of two signs. Multiplying by the third sign gives `00011` because all five signs multiply to +1. The 15 extra edges from sign multiplication form the **Petersen graph**.

[![The Petersen graph. Position pair 12 connects to the three disjoint pairs 34, 35 and 45.](figures/petersen.svg)](https://polylabs-research.net/prime-geometry#boundary)

[Select a vertex on the site](https://polylabs-research.net/prime-geometry#boundary) to see the three neighbours of any pair.

## When pairs overlap

When consecutive pairs share a member, a piece can move more than once per turn. Put two pieces on a chain of *L* links, with *L* twos available when both pieces are at zero. Their site numbers *i* and *j* must satisfy 0 ≤ *i* ≤ *j* and *i* + *j* ≤ *L*.

Read *j* across and *i* upwards from zero. Marks with the same shape in a panel belong to the same cycle.

[![On a nine-link chain one cycle covers all 30 positions. At fifteen links the 72 positions split into cycles of lengths 22, 24 and 26.](figures/chains.svg)](https://polylabs-research.net/prime-geometry#chains)

At nine links, one cycle covers the whole triangle. Add a third piece with the same nine twos and the walk splits into seven cycles. The [two-piece criterion](THEORY.md#the-single-cycle-criterion) uses primes and doubling. The prime comes from the length of the chain. These results make no prediction about the distribution of twin primes.

## Reproduce the results

Run from the repository root with Python 3.10 or later. The scripts use only the standard library.

```sh
python3 check.py
python3 figures.py
python3 short_returns.py
python3 return_figure.py
```

The [verifier](check.py) compares direct exchanges with an independent path count on 77 grids covering 53,233 starts. It also checks chain lengths 1 through 64 and the three-piece example. The [original figure script](figures.py) regenerates the two-turn, Petersen and chain figures.

The [short-return checks](short_returns.py) compare the predictions with the published turn rule on 136 grids covering 1,114,095 starts. The [ring figure script](return_figure.py) draws the two new diagrams. The [Lean proofs](lean/README.md) check the ring updates, the transfer between rows, the period change, the arithmetic and selected examples.

## Source and licence

[Geometry atlas](https://polylabs-research.net/geometry-atlas) and [Primes](https://polylabs-research.net/primes) · PolyLabs Research · 16 December 2026. The [research note](https://polylabs-research.net/prime-geometry) has not undergone peer review.

[Apache 2.0](LICENSE) for code · [CC BY 4.0](LICENSE-CC-BY-4.0) for text and figures · [Attribution](NOTICE)
