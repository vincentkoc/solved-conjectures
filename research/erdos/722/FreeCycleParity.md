# Parity of cyclic Steiner packings with arbitrary fixed points

Let $D$ be an ordinary Steiner pair design $S(2,5,v)$ and let $U$ be **any** subset of its vertices. Write $N=v-|U|$. For every odd $N\ge61$, there is a permutation $g$ fixing $U$ pointwise and acting as one cycle on its complement. Its first $N$ powers give $N$ distinct labelled copies of the input design. For every $0\le i<j<N$,
$$
 g^i D\cap g^j D=\{B\in D:B\subseteq U\}.
$$
In particular these copies are block-disjoint whenever $U$ contains no block. Both $D$ and $U$ are prescribed. The threshold depends only on the number of free vertices, even if the ambient order and the fixed set are much larger. [Generator and indexed copies](Erdos722FreeCycleGenerator.lean) · [Exact common restriction](Erdos722ExactFreeCycles.lean)

The universal property has an **exact eventual parity spectrum**. For each $N\ge60$, it holds for every such input with $N$ free vertices if and only if $N$ is odd. For every even $N\ge2$, every input design of order $v>N+5\binom N2$ admits a choice of free vertices for which every cyclic labelling fails. Such design orders exist by the checked ordinary five-point spectrum. The converse concerns the universal property. The proof gives 60 as a sufficient cutoff. With $U=\varnothing$, the exact unmarked spectrum at $v\ge60$ is $v\equiv1,5\pmod{20}$. At every such order a design exists and a full $v$-cycle generates $v$ pairwise block-disjoint labelled copies. At $v=61$ this gives 61 copies. At $v=81$ it works for every six marked points, leaving 75 free points. [Parity equivalence and counterexamples](Erdos722FreeCycleParity.lean) · [Ordinary design orders](Erdos722FiveExactSpectrum.lean)

## Counts on the free points

Choose cyclic labels on the free points uniformly at random. A match between distinct blocks under a shift requires their traces on $U$ to coincide. Trace size at least two already identifies the block. Let $b$ count empty-trace blocks and $s_x$ count blocks with trace $\{x\}$, for $x\in U$. Each empty-trace block uses ten different free pairs. The four free vertices in blocks through a given $x$ are disjoint between those blocks. Over all singleton traces, each block uses six free pairs, and no pair can occur twice. Consequently
$$
 20b\le N^2,\qquad 48\sum_{x\in U}s_x^2\le N^3.
$$
More generally, if $f_j$ counts the blocks with $j$ free vertices, then $f_j\binom j2\le\binom N2$. These inequalities allow all traces to be counted without any bound on $|U|$. [Free-pair count](Erdos722FreePairResources.lean) · [Summing over traces](Erdos722FreeTraceLayers.lean) · [Squared trace bounds](Erdos722AmbientFreeTraceCost.lean)

A pair of different blocks shares at most one vertex. For free parts of size $j$, a nonzero shift therefore has match probability at most $1/\binom{N-j}{j}$ by the earlier injective-labelling count. Reversal handles both signs of a shift. Testing $\lfloor N/2\rfloor$ representatives gives the first two terms in the bound below. [Distinct block events](Erdos722DistinctHalfShiftEvents.lean) · [Binomial match count](Erdos722BinomialMatchBound.lean)

A self-match needs a different count. The order of a nonzero shift preserving a free set must divide its cardinality. When $N$ is odd and that cardinality lies between one and five, the only possibilities are $q=3$ and $q=5$, each with a shift of order $q$. The invariant $q$-set is an entire fibre of multiplication by $q$ on $\mathbb Z/N\mathbb Z$. These full fibres are disjoint, so there are at most $N/q$ of them. The probability that a prescribed $q$-set gets any periodic labelling is at most $N/(q\binom Nq)$. This counts all possible periods for that block at once. [Full torsion fibres](Erdos722CyclicTorsionRows.lean) · [Prime-sized periodic subsets](Erdos722PrimePeriodicSubsets.lean) · [Self-match probability](Erdos722PeriodicLabellingMass.lean) · [All external self-matches](Erdos722PeriodicFreeBlocks.lean)

Combining the four contributions, the fraction of bad labellings is at most
$$
 F(N)=\frac{N^5}{800\binom{N-5}{5}}+
       \frac{N^4}{96\binom{N-4}{4}}+
       \frac{N^3}{18\binom{N}{3}}+
       \frac{N^3}{100\binom{N}{5}} .
$$
Each ratio $n^i/\binom{n-a}{j}$ is nonincreasing once $0<n$, $a+j\le n$ and $i\le j$. The falling-factorial comparison gives $F(N)\le F(60)=4180324110/4188557087<1$ for $N\ge60$. Thus one labelling avoids all matches outside $U$ simultaneously. [Ratio comparison](Erdos722ScaledBinomialRows.lean) · [Exact numerical bound](Erdos722FreeCycleBudget.lean) · [Combined cost](Erdos722FreeEventCharge.lean) · [Good labelling](Erdos722OddFreeLabellings.lean)

## Why the half-turn can force a shared block

Choose $N$ free points with at most two on each block. A greedy construction works under $v>N+5\binom N2$. After $j$ choices, the old vertices and the blocks determined by their pairs forbid at most $j+5\binom j2$ candidates. If $N$ is even, any $N$-cycle has a half-turn exchanging two free vertices. The unique block through this pair has three fixed vertices. The half-turn therefore preserves that external block, contradicting the required intersection with the original copy. [Greedy construction in an arbitrary input design](Erdos722GreedyFreeCaps.lean) · [Half-turn obstruction for every labelling](Erdos722HalfTurnObstruction.lean)

## Sources and scope

DeepMind asks for ordinary design existence at all sufficiently large admissible orders for each $1\le r<k$. Keevash proved the classical existence theorem. Here $r=2,k=5$, and the question concerns powers of one permutation of a given design. Chee, Colbourn, Furino and Kreher studied cyclic shifters for large sets with specified symmetry. Teirlinck studied large sets of triple systems with holes. The fixed-face notebook theorem covers a marked four-point face at all admissible design orders. Its arithmetic rules out periodic blocks. The present theorem permits arbitrary marked points, including free orders divisible by three or five, and gives a converse in the universal quantifier. [Canonical Erdős 722](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Keevash](https://arxiv.org/abs/1401.3665) · [Chee, Colbourn, Furino and Kreher](https://ajc.maths.uq.edu.au/pdf/2/ocr-ajc-v2-p111.pdf) · [Teirlinck](https://doi.org/10.1002/jcd.3180010108) · [Earlier fixed-face theorem](SharpFivePointFaceOrbits.md)

The live DeepMind, LTS, OMA and personal notebook searches located the Erdős–Hanani approximate packing, the three recorded reductions and the earlier fixed-point packings. None of their inspected statements gives the parity criterion for all fixed sets of an arbitrary input. [Erdős–Hanani](https://github.com/google-deepmind/formal-conjectures/pull/4248) · [LTS catalogue](https://lefttosolve.com/api/solved) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/issues/17505) · [Earlier subsystem theorem](FixedSubsystemPackings.md)

Lean 4.33.1 independently rebuilt and kernel-replayed 103 modules with 139 internal import edges. All 18 new objects matched their strict builds byte-for-byte. The 42 new declarations and eight prerequisites used only standard axioms. Eleven typed fixtures checked the pinned host statement, ordinary divisibility, the universal parity equivalence, the exact unmarked spectrum, the orders 60, 61 and 75, the literal generator, the budget and the half-turn obstruction. Only the pinned canonical general conjecture carried its existing placeholder axiom.

From the pinned Formal Conjectures Lake environment, run `lake env python3 "$runner" Erdos722FreeCycleGenerator`, with `runner` set to the notebook's `scripts/replay-research`.
