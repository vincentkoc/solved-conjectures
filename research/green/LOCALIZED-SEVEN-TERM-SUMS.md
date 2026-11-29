# Inserting one point into a three-flat avoider

Let $A$ be a set of at least five points in a finite binary vector space $G$, and suppose $A+A$ contains no translate of a three-dimensional subspace. For a new point $x$, inserting $x$ creates such a translate exactly when at least one of the following holds.

1. Three distinct points of $A$ sum to $x$.
2. Five distinct points of $A$ sum to $x$.
3. Some fifteen-point subset $D$ of $A$ sums to $x$, and at least seven different seven-element subsets of **that same** $D$ also sum to $x$.

The test counts unordered subsets. In the third case it uses only sums and cardinalities. [Insertion criterion](Green51LocalizedOddSumTest.lean) · [Earlier affine-rank test](AFFINE-THREE-SPACE-RANKS.md)

## Why seven representations occur

Take a sixteen-point set $B$ of sum zero whose double contains no linear three-space. If $r$ is its affine rank, every $x\in B$ has exactly $2^{14-r}-1$ seven-term representations in $B\setminus\{x\}$. Erasing $x$ preserves the affine span. Every nonempty even zero-sum subset of the remaining fifteen points has size eight, and its complement among those fifteen is a seven-term representation of $x$. Counting the kernel of the augmented columns gives the formula. [Even zero sums](Green51EvenZeroSubsetCount.lean) · [Complement bijection](Green51PuncturedRelationCount.lean) · [Marked-point count](Green51MarkedRelationRank.lean)

| Affine rank of $B$ | 10 | 11 | 12 | 13 | 14 |
| --- | ---: | ---: | ---: | ---: | ---: |
| Seven-term representations at each marked point | 15 | 7 | 3 | 1 | 0 |
| Affine three-space in $B+B$ | Yes | Yes | No | No | No |

Every column occurs. Removing the marked point always gives an avoider with no three- or five-term representation of that point. The rank-eleven example attains seven in a failed insertion. [Five punctured models](Green51MarkedRankExamples.lean) · [Sixteen-point orbit classification](SIXTEEN-ZERO-SUM-ORBITS.md)

## Why the fifteen points matter

For each positive $m$, take $m$ independent blocks in $\mathbb F_2^{6m}$. A block consists of six coordinate vectors and their sum. The $7m$ points give exactly $m$ seven-term representations of zero and no three- or five-term representation. Adding zero still leaves the double free of affine three-spaces. Indeed, every zero-sum subset of the unmarked points is a union of full blocks. After inserting zero, such subsets have sizes congruent to zero or one modulo seven, which excludes sizes four, six and sixteen. [Independent blocks](Green51IndependentSevenBlocks.lean) · [Arbitrarily many harmless representations](Green51DispersedSevenSums.lean)

## How many insertions remain

Write $k=|A|$ and let $I$ be the number of new points that preserve avoidance. Counting the three types of obstruction gives

$$
7|G|\le 7\left(I+k+\binom{k}{3}+\binom{k}{5}\right)+\binom{k}{7}.
$$

Every blocked point outside the three- and five-term sums consumes at least seven different seven-subsets. Each seven-subset contributes to just one point. In particular every inclusion-maximal avoider with $k\ge5$ satisfies
$$
35280|G|\le k^7+294k^5+5880k^3+35280k.
$$
Consequently, along any sequence of such maximal avoiders in growing spaces, $\liminf k/|G|^{1/7}\ge35280^{1/7}$. Four-point affine planes give the smaller maximal examples excluded by the size hypothesis. [Insertion count](Green51InsertionMassBound.lean) · [Polynomial bound](Green51MaximalAvoiderLowerBound.lean)

Czerwinski and Pott give the related triple-sum criterion for extending a binary Sidon set in Proposition 2.2, with attribution to their reference 13. Here the forbidden configuration is an affine three-space in the double. Green's general density problem remains open. [Czerwinski and Pott](https://arxiv.org/pdf/2304.07906#page=4) · [Pinned Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)
