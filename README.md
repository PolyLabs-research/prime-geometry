# The geometry of prime sums

[**Read the interactive note at PolyLabs Research**](https://polylabs-research.net/prime-geometry) · [Proofs](THEORY.md) · [Python verifier](check.py)

Write **161** as 11 + 17 + 29 + 41 + 59 + 2 + 2. Trade 11 and a 2 for 13, then 17 and the other 2 for 19. Now there’s no 2 left to turn 29 into 31. Can you get every starting term back after two turns?

[![Two walks through five pairs. At 161 no start returns after two turns. At 163 the choices 10101 and 01010 return.](figures/two-turns.svg)](https://polylabs-research.net/prime-geometry#walk)

A turn visits **(11, 13), (17, 19), (29, 31), (41, 43), (59, 61)** in order. Choose one member of each pair. A lower member (`0`) goes up if a 2 is available. An upper member (`1`) comes down and releases a 2. Each successful exchange follows an edge of a five-dimensional cube.

At 161, we can afford at most two upper choices. That leaves 1 + 5 + 10 = 16 corners. At **163**, a third 2 opens another ten corners. Exactly two starts now return, alternating between heights two and three. [Try both walks →](https://polylabs-research.net/prime-geometry#walk)

## The two-turn rule

Take **n** disjoint pairs two apart and **b** spare twos when all choices are low, with 1 ≤ b ≤ n. Visit each pair once per turn, repeating the same order.

**A returning start exists exactly when 2b > n.** A return requires every visit to succeed. If the first turn reaches height *h*, the second reaches *n − h* at the same step. Both must fit at or below the limit, so the path has to stay between *n − b* and *b*. [Read the proof](THEORY.md#the-two-turn-criterion).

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

Run from the repository root with Python 3.10 or later. Both scripts use only the standard library.

```sh
python3 check.py
python3 figures.py
```

The [verifier](check.py) compares direct exchanges with an independent path count on 77 grids covering 53,233 starts. It also checks chain lengths 1 through 64 and the three-piece example. The [figure script](figures.py) regenerates all three SVGs from the rules.

## Source and licence

[Geometry atlas](https://polylabs-research.net/geometry-atlas) and [Primes](https://polylabs-research.net/primes) · PolyLabs Research · 16 December 2026. The [research note](https://polylabs-research.net/prime-geometry) has not undergone peer review.

[Apache 2.0](LICENSE) for code · [CC BY 4.0](LICENSE-CC-BY-4.0) for text and figures · [Attribution](NOTICE)
