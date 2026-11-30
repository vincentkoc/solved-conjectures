# Cyclic powers of five-point Steiner designs

Every ordinary Steiner system $S(2,5,v)$ with $v\ge21$ admits a single $v$-cycle whose $v$ powers give pairwise block-disjoint copies of the prescribed design. The complete existence spectrum for $v\ge2$ is
$$
v\ge21,\qquad v\equiv1\ \text{or}\ 5\pmod{20}.
$$
For $v=5$ the whole vertex set is the unique block and survives every permutation. The ordinary design spectrum excludes the other orders outside the displayed classes. [Full equivalence and every-input theorem](Erdos722CompleteUnmarkedFiveCycles.lean) · [Ordinary five-point spectrum](Erdos722FiveExactSpectrum.lean)

## Arbitrary fixed vertices

Let $D$ be the input design, let $U$ be any subset of its vertices, and let $N=v-|U|\ge23$. Write $I=\{B\in D:B\subseteq U\}$. There is a permutation $g$ fixing $U$ pointwise and acting as a single $N$-cycle on its complement with the following property. For every set $S$ of exponents modulo $N$ on which $a\mapsto 2a$ is injective, the copies $g^aD$, $a\in S$, are distinct, and every two intersect in exactly $I$. The same $g$ works for all such $S$. Lean uses a cyclic labelling of the free points and translation by one as $g$. [Simultaneous labelling](Erdos722DistinctDoublePowers.lean) · [Permutations and powers](Erdos722CyclicCopies.lean)

For each prescribed $S$, injectivity of doubling is also necessary for this guarantee over all $D,U$. When $N$ is odd all $N$ exponents work. For even $N$, doubling identifies just the pairs $\{a,a+N/2\}$. One may select at most one member of each pair, and the first $N/2$ exponents attain that maximum. A single adverse choice of $U$ in each sufficiently large design witnesses every forbidden pair. Choose $N$ free points meeting each block in at most two vertices. A nonzero involution exchanges a pair of free points and preserves their unique block, whose other three vertices are fixed. Translating that block gives an extra intersection for every antipodal pair, under every labelling. The existence proof for the marking needs $v>N+5\binom N2$. The cutoff 23 in the positive theorem is sufficient. [Converse and universal equivalence](Erdos722SelectedPowerSpectrum.lean) · [Greedy cap](Erdos722GreedyFreeCaps.lean)

## Counting shared pairs

Each pair of free vertices belongs to exactly one block. Writing $f_j$ for the number of blocks with $j$ free vertices gives
$$
\sum_{B\in D}\binom{|B\setminus U|}{2}=\binom{N}{2},
\qquad 3f_3+6f_4+10f_5\le\binom{N}{2}.
$$
Distinct blocks can agree after translation only when they have the same trace on $U$, of size zero or one. There are $f_5$ empty-trace blocks. For the singleton-trace counts $s_x$, the four free vertices of each block are disjoint across blocks with trace $\{x\}$, giving $4\sum_x s_x^2\le Nf_4$. A free set of size at most five that is invariant under a shift with nonzero double has size and period order both equal to $q\in\{3,4,5\}$. It fills a whole fibre of multiplication by $q$. [Pair partition](Erdos722SharedFreePairBudget.lean) · [Singleton traces](Erdos722FreeTraceLayers.lean) · [Period classification](Erdos722NoninvolutivePeriods.lean)

For a uniform labelling, the union bound on the fraction with an unwanted match is at most
$$
\frac{6f_3}{N^2}G_3+\frac{12f_4}{N^2}G_4+\frac{20f_5}{N^2}G_5,
$$
where
$$
G_3=\frac{N^3}{18\binom N3},\qquad
G_4=\frac{N^4}{96\binom{N-4}4}+\frac{N^3}{48\binom N4},\qquad
G_5=\frac{N^5}{800\binom{N-5}5}+\frac{N^3}{100\binom N5}.
$$
The coefficients sum to at most one. Each rate decreases weakly for $N\ge23$, and each is at most $19/20$ at 23. Thus at least one labelling avoids all the unwanted events. [Numerical rates](Erdos722FreeLayerRates.lean) · [Joint bound](Erdos722JointEventCharge.lean) · [Avoidance](Erdos722NoninvolutiveLabellings.lean)

For the unmarked endpoint $v=21$, a self-match is impossible since $\gcd(21,5)=1$. There are 21 blocks, 10 shifts up to reversal and $21\cdot20$ ordered pairs of distinct blocks. Their total probability is at most $10\cdot21\cdot20/\binom{16}{5}=25/26$. The checked lemma works for any ordinary pair design with block size $k$, $2k\le v$, $\gcd(v,k)=1$ and $\lfloor v/2\rfloor\,|D|(|D|-1)<\binom{v-k}{k}$. [Off-diagonal criterion and order 21](Erdos722OffDiagonalUnmarkedCycles.lean)

## Sources and scope

The pinned DeepMind statement asks for ordinary existence for all $1\le r<k$ at all sufficiently large admissible orders. Keevash proved that classical theorem. The present proofs use its exact block predicate at $(r,k)=(2,5)$ and establish the stated packing quantifiers. The earlier notebook result gave a parity test for taking *all* powers when $N\ge60$. The selected-power theorem identifies the individual exponent sets, and its unmarked specialization reaches every nontrivial design order. [Canonical Erdős 722](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Keevash](https://arxiv.org/abs/1401.3665) · [Earlier parity result](FreeCycleParity.md)

Chee, Colbourn, Furino and Kreher studied cyclic shifters for large sets of designs. Kolotoğlu and Magliveras constructed 912 mutually disjoint projective planes of order four. The order-21 statement here concerns 21 powers of a single full cycle applied to a prescribed design. The marked theorem additionally fixes any prescribed set of vertices and identifies the common blocks of each pair. The live DeepMind file at commit `d0fda093` was byte-identical to the pinned source. The live overlap check found the Erdős–Hanani approximate-packing development and the three LTS reductions under the OMA parent. [Cyclic shifters](https://ajc.maths.uq.edu.au/pdf/2/ocr-ajc-v2-p111.pdf) · [Kolotoğlu and Magliveras](https://doi.org/10.1016/j.disc.2013.06.002) · [Live host comparison](https://github.com/google-deepmind/formal-conjectures/blob/d0fda0934a9d758a213534fe0c14936c4386f777/FormalConjectures/ErdosProblems/722.lean) · [DeepMind packing PR](https://github.com/google-deepmind/formal-conjectures/pull/4248) · [LTS catalogue](https://lefttosolve.com/api/solved) · [OMA reduction](https://github.com/lefttosolve2/open-math-agents/issues/17505)

Lean 4.33.1 independently rebuilt and kernel-replayed 106 modules with 147 internal import edges. All nine new objects matched their strict builds byte-for-byte. The 23 new public declarations and eight prerequisites used only standard axioms. Ten typed examples checked the canonical statement, ordinary divisibility, simultaneous labelling, the antipodal pair at 24, literal permutation powers, the pair partition, the orders 21 and 25, and the complete unmarked spectrum. The pinned general conjecture carries its existing placeholder axiom.

From the pinned Formal Conjectures Lake environment, run `lake env python3 "$runner" Erdos722CompleteUnmarkedFiveCycles`, with `runner` set to the notebook's `scripts/replay-research`.
