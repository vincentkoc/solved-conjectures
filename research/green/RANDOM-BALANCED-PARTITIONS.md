# Failure probability for balanced partitions

Let \(A_n\subseteq\mathbb F_2^n\) contain at least half the cube. Choose uniformly from all label assignments that partition \(A_n\) into \(L_n\) parts of prescribed balanced sizes. The first \(|A_n|\bmod L_n\) parts have the ceiling size and the rest have the floor size. A partition succeeds if one nonempty affine subspace of codimension at most \(b_n\) lies in every part's sumset after every deletion of at most \(t_n\) points from each part.

Write \(F_n\) for the number of failing assignments divided by the number of balanced assignments. Suppose
\[
 \frac{\log_2 L_n}{n}\to\beta>0,\qquad
 \frac{\log_2(t_n+1)}{n}\to\alpha,\qquad
 2\beta+\alpha<1,\qquad 1\le b_n=o(n).
\]
Then \(0<F_n<1\) eventually and
\[
 \frac{\log_2(-\log F_n)}{n}\longrightarrow 1-2\beta .
\]
Thus allowing the partition to choose any flat of sublinear codimension gives the same exponential rate in the double logarithm as requiring a hyperplane. The conclusion holds along every sequence of eligible input sets. The Lean limit uses natural logarithms. [Partition frequency](random-balanced-partitions/Green51RandomPartitionFrequencyLaw.lean.in) · [Balanced partition existence](COMMON-FLAT-PARTITIONS.md)

For the upper bound, fix a popular hyperplane of the input. Under a uniform permutation of \(A_n\) each part is uniform among subsets of its prescribed size. Conditioning independent Bernoulli sampling at its mean size costs at most \(|A_n|+1\), by the binomial mode. A union bound over the parts and points of the hyperplane now controls simultaneous deletion failure. The permutation identity reuses the exact block count from the [Steiner refinement proof](../erdos/722/Erdos722UniformRefinementBlocks.lean). [Fixed-size sampling bound](random-balanced-partitions/Green51FixedSizeDirectionTails.lean) · [Uniform labelled assignments](random-balanced-partitions/Green51UniformBalancedColourings.lean)

For the lower bound, take a set of nonzero directions meeting every affine flat of codimension at most \(b\). Its size is at most \(\sum_{j=0}^{b}\binom nj\), whose logarithm is \(o(n)\) when \(b=o(n)\). Count floor-sized parts that avoid all those sums. Each new point rules out at most one further point for each forbidden direction. The resulting fraction supplies a positive lower bound on failure even before erasures. [Avoidance probability](random-balanced-partitions/Green51ExcludedDirectionProbability.lean) · [Sublinear blocking cost](random-balanced-partitions/Green51SublinearBlockingBudget.lean)

Erdős and Nathanson used random colourings to split infinite additive bases with sufficiently many representations. Christofides and Markström studied diameter two for independent random Cayley generating sets, including elementary abelian groups. Lladser, Potočnik, Širáň and Wilson estimated diameter-two probabilities with a uniformly chosen generating set of fixed size. Here the ambient input set is prescribed, the partition sizes are exact, and all parts need a common target after erasures. [Erdős–Nathanson](https://old.renyi.hu/~p_erdos/1988-25.pdf) · [Fixed-size Cayley generating sets](https://dmtcs.episciences.org/articles/588) · [Christofides–Markström](https://arxiv.org/abs/1108.3547) · [Christofides–Markström–Savvidou](https://arxiv.org/abs/2605.29457) · [Pinned Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

## Replay

Use the pinned Formal Conjectures checkout and TCSlib source described in the [affine multiplicity note](AFFINE-SUM-MULTIPLICITY.md#replay). The driver follows the Green and Erdős notebook imports. The finite sampling and avoidance results can also run in the ordinary notebook checker.

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51FixedSizeDirectionTails Green51BalancedPartitionFailureLower
work=$(mktemp -d)
lake env python3 "$NOTEBOOK/research/green/affine-sum-multiplicity/replay-affine-multiplicity" \
  "$TCS" "$work/bonami" --notebook "$NOTEBOOK" --modules Green51RandomPartitionFrequencyLaw
```
