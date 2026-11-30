# Mixing matchings in the Green 51 dimension bound

For every fixed \(c>0\) with \(1<2\pi c^2<59/39\), the largest affine dimension guaranteed in the sumset of a set of density \(1/2-c/\sqrt n\) is exactly \(n-2\) for all sufficiently large \(n\). For instance, \(2\pi c^2=62/41\) lies above the previous upper endpoint \(77/51\). Kohlmeyer and Kruer proved bounded codimension for every fixed \(c\). [Exact dimension theorem](sumset-private-matching-mixing/Green51MixedMatchingThreshold.lean) · [Previous four-coordinate estimate](FOUR-COORDINATE-MATCHINGS.md) · [Kohlmeyer and Kruer](https://liamkruer.com/assets/work/conjectures/problems/green-51/paper/proof.pdf)

## One private coordinate

In a six-vertex block, each parity coordinate marks some edges. It outputs one on a matching when it marks an odd number of the matching's edges. If a block has only one private coordinate, either a perfect matching outputs zero there, or there is a cyclic walk of five edges in which neighbors are disjoint and carry the same private mark. Choosing a consecutive pair uniformly in the latter case always uses two edges and outputs zero on the private coordinate.

For the existence proof, a perfect matching with three marked edges supplies a five-step walk through those three edges. If every perfect matching has exactly one marked edge, the mark has score zero in the preceding parity estimate and must be a full vertex star. The five other vertices supply a pentagon of disjoint consecutive edges outside the star. A separate enumeration on actual vertex pairs found a perfect even matching for 32,736 of the 32,768 marks, a wholly marked perfect matching for another 26, and the six stars in the remaining cases. [One-coordinate alternative](sumset-private-matching-mixing/Green51PrivateOddCycleChoice.lean)

## How much shared support the choices consume

Use a fixed matching in some blocks and choose a consecutive pair independently in each of \(D\) other blocks. Turn off the fixed blocks first. The \(2D\) selected edges have no private output, so expansion requires the sum of shared hit probabilities to be at least \(2D\). Every bit changes an even number of times around a five-step walk, at most four times. Its mean sign therefore lies in \([-3/5,1]\). This interval is closed under multiplication, so each shared hit probability \(p\) is at most \(4/5\) even after the blocks are combined. Restoring the fixed matchings changes that probability to either \(p\) or \(1-p\). Both are at most \(1-p/4\). Thus the total private matching deficit plus \(D/2\) fits within the shared support. [Product signs](sumset-private-matching-mixing/Green51IndependentMatchingSigns.lean) · [Shared-support bound](sumset-private-matching-mixing/Green51MixedMatchingBudget.lean)

Let \(B\) be the number of blocks, \(e\) the total number of output coordinates, and \(U\) the total private loss from the earlier partial-matching experiment. Combining the new bound with that experiment gives \(30B+2U/3\le9e\). If \(E\) counts blocks whose numbers of private coordinates differ from both zero and three, then \(1350B+4E\le405e\). In particular equality \(10B=3e\) forces private counts of zero or three in every block. [Block choices](sumset-private-matching-mixing/Green51PrivateBlockPlans.lean) · [Support and stability](sumset-private-matching-mixing/Green51MixedPrivateBalance.lean)

The six-point rank reduction gives \(59m\le39n+94\) for the shortest odd circuit when the difference set meets the kernel of every two-output linear map. Writing \(h_j=1/2-\binom{2k}{k}/(2\cdot4^k)\), \(k=\lfloor j/2\rfloor\), the dimension is exactly \(n-2\) if \(n\ge2\), \(39n+94<59(2s+3)\), and \(h_{2s}<\alpha\le h_n\). At \(n=4096\) this lowers the threshold to \(h_{2708}\). [Rank bound](sumset-private-matching-mixing/Green51MixedMatchingRank.lean) · [Finite specialization](sumset-private-matching-mixing/Green51MixedMatchingThreshold.lean)

Independent qualification checked 93 notebook source hashes and 96 kernel objects. There were 81 prior dependency-closed receipts and 15 fresh checks, including both pinned host modules and the literal comparison. The 12 new modules matched independently compiled objects byte for byte. All 34 new declarations and 394 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51MixedMatchingThreshold
~~~
