# Choosing a hyperplane before or after deletions

Let \(A\subseteq\mathbb F_2^n\) have \(2^{n-1}\) points. An adversary removes at most \(t\) points, leaving \(B\). If the hyperplane must be chosen from \(A\) before the deletions, the first budget at which the guarantee can fail is of order \(2^n\log(n)/n\). If the hyperplane can be chosen from \(B\), the first such budget is exactly
\[
T_n=\frac{2^{n\bmod2}}2\binom{2\lfloor n/2\rfloor}{\lfloor n/2\rfloor}
\qquad(n\ge2).
\]
Here each guarantee means that the chosen affine hyperplane lies in the ordinary sumset \(B+B\). The normalized threshold \(T_n\sqrt{n}/2^n\) tends to \(1/\sqrt{2\pi}\). The ratio of the preselected budget to \(T_n\) tends to zero, even if the preselected flat may have any fixed positive codimension. [Exact half-density thresholds](affine-deletion-budgets/Green51HalfDeletionBudgets.lean.in) · [Wallis limit](affine-deletion-budgets/Green51AdaptiveWallisLimit.lean.in) · [Comparison](affine-deletion-budgets/Green51DeletionBudgetComparison.lean.in)

## Arbitrary sizes and codimensions

For \(|A|=k\le2^n\), let \(M_b(k)\) be the largest ordered multiplicity guaranteed everywhere on some nonempty affine flat of codimension at most \(b\). The two quantifier orders give exact tests.

| Choice of flat | Guarantee after up to \(t\) deletions |
| --- | --- |
| Choose a flat from \(A\) that works for every remainder | \(2t<M_b(k)\) when \(b<n\) |
| Choose a flat separately for each remainder | \(M_b(\max(k-t,0))>0\) |

For \(z\ne0\), the ordered representations of \(z\) in \(A+A\) come in disjoint pairs. Erasing one point from each pair costs exactly \(r_A(z)/2\) and destroys \(z\). Conversely each deletion destroys at most two ordered representations. In the second row, every set of the reduced size can be extended to an initial set of size \(k\). The sharp ordinary hyperplane threshold, together with the Wallis estimate for the middle layer, gives the displayed formula. The fixed-flat bound uses the half-density multiplicity theorem. [Exact erasure](affine-deletion-budgets/Green51DestroyOneSum.lean) · [Both quantifier orders](affine-deletion-budgets/Green51DeletionQuantifiers.lean) · [Exact complementary threshold](COMPLEMENTARY-AFFINE-MULTIPLICITY.md) · [Fixed-flat multiplicity](AFFINE-SUM-MULTIPLICITY.md) · [Sanders](https://arxiv.org/abs/1003.5649)

In dimension three, take \(A=\{0,e_1,e_2,e_3\}\). The intersection of the four sumsets after a single deletion is \(\{0\}\). Every one of those deletions still leaves a plane in the sumset. In fact every four-point input in this dimension admits the latter guarantee. [Kernel-checked example](affine-deletion-budgets/Green51FourPointDeletionWitness.lean.in)

## Replay

From the pinned Formal Conjectures checkout, set the notebook and TCSlib source paths as in the affine multiplicity proof. The exact arbitrary-size tests run with the ordinary notebook checker.

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51DeletionQuantifiers
work=$(mktemp -d)
lake env python3 "$NOTEBOOK/research/green/affine-sum-multiplicity/replay-affine-multiplicity" \
  "$TCS" "$work/bonami" --notebook "$NOTEBOOK" \
  --modules Green51DeletionBudgetComparison Green51FourPointDeletionWitness
```
