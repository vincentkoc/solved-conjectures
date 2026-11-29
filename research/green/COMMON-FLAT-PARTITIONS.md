# Balanced partitions sharing a hyperplane

Let \(A\subseteq\mathbb F_2^n\) have density at least one half. Partition **all** its points into \(L\) labelled parts whose sizes differ by at most one. A single affine hyperplane \(S\) must lie in every part's sumset after an adversary deletes up to \(t\) points from each part. The partition and \(S\) are chosen before any deletions.

Suppose \(\log_2 L_n/n\to\beta\) and \(\log_2(t_n+1)/n\to\alpha\), with \(L_n>0\) eventually. If \(2\beta+\alpha<1\), every sequence of eligible inputs admits such partitions eventually. If \(2\beta+\alpha>1\), even unrestricted part sizes cannot suffice. The theorem leaves equality open. The Lean statement uses natural logarithms, with boundary \(\log 2\). Its target is a nonempty affine subspace of codimension at most one, which contains an affine hyperplane in every positive dimension. [Balanced exponent theorem](common-flat-partitions/Green51BalancedPartitionBoundary.lean.in) · [Counting obstruction](common-flat-partitions/Green51ColourPackingObstruction.lean)

Write \(N=2^n\) and \(\ell=\lfloor\log_{16}n\rfloor\). For all sufficiently large \(n\), \(2L\le N\) and \(256nL^2(t+n+1)\le N\ell\) suffice. The first \(|A|\bmod L\) parts have the ceiling size, and the remaining parts have the floor size. At density at least \(1/2-c/\sqrt n\), for each fixed \(c\ge0\), \(2L\le N\) and \(32nL^2(t+n+1)\le N\) yield the same conclusion on a **linear** subspace of codimension bounded in terms of \(c\). The input, the partition and the adversary can vary with \(n\). [Half density](common-flat-partitions/Green51BalancedHyperplaneBudget.lean.in) · [Near-half linear theorem](common-flat-partitions/Green51BalancedLinearPartition.lean.in)

Erdős and Nathanson used random colouring to partition integer bases under representation hypotheses. Here each colour of a uniformly labelled finite set is a Bernoulli sample. For any target \(D\), \(8L^2(t+n+1)\) ordered representations of each \(z\in D\) suffice to produce \(L\) disjoint parts withstanding the erasures on that same \(D\), provided \(L\le N\). Starting with \(2L\) colours leaves at least \(L\) classes of size at most \(\lfloor |A|/L\rfloor\). Select these classes and distribute the unused points to prescribed sizes. Enlargement preserves the deletion guarantee. Conversely, counting representations in the smallest part gives \(L^2(t+1)\le N\) on a hyperplane in dimensions \(n\ge2\). [Erdős and Nathanson, *Partitions of bases into disjoint unions of bases*](https://old.renyi.hu/~p_erdos/1988-25.pdf) · [Marginal law](common-flat-partitions/Green51ColourMarginalLaw.lean) · [Colouring estimate](common-flat-partitions/Green51ErasureResistantColouring.lean) · [Prescribed part sizes](common-flat-partitions/Green51PrescribedSubbasisSizes.lean)

The popular affine hyperplane uses the [Bonami inequality](AFFINE-SUM-MULTIPLICITY.md). The linear application uses the [Kohlmeyer–Kruer separator and Faldor formalization](POPULAR-LINEAR-SCALE.md). The [single-part deletion bounds](SPARSE-ERASURE-COST.md) supply the counting obstruction.

## Replay

From the pinned Formal Conjectures Lake checkout, set `NOTEBOOK` and `TCS` as in the [affine multiplicity note](AFFINE-SUM-MULTIPLICITY.md#replay).

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51PrescribedSubbasisSizes Green51ColourPackingObstruction
work=$(mktemp -d)
lake env python3 "$NOTEBOOK/research/green/affine-sum-multiplicity/replay-affine-multiplicity" \
  "$TCS" "$work/bonami" --notebook "$NOTEBOOK" --modules Green51BalancedPartitionBoundary Green51BalancedHyperplaneBudget
```

For the linear statement, use the pinned Faldor snapshot in [Sparse witnesses](SPARSE-SUMSET-WITNESSES.md#replay). In the same shell, copy the two linear sources to their Lean filenames and replay the endpoint.

```sh
for name in Green51CommonSubspacePartition Green51BalancedLinearPartition; do
  cp "$root/common-flat-partitions/$name.lean.in" "$root/common-flat-partitions/$name.lean"
done
lake env python3 "$snapshot/scripts/replay-research" Green51BalancedLinearPartition
```
