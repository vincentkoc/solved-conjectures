# Lists of hyperplanes after point deletions

A set \(A\subseteq\mathbb F_2^n\) may nominate up to \(L\) affine flats after seeing \(A\). After an adversary removes \(t\) points, at least one nominated flat must lie in the new sumset. Let \(M_b(k)\) denote the largest ordered multiplicity guaranteed on a nonempty flat of codimension at most \(b\) at size \(k\).

For every \(b<n\) and \(k\le2^n\), there is one \(k\)-point input \(A\) on which **every** list of \(L\) eligible flats can be defeated with at most \(L\lfloor M_b(k)/2\rfloor\) deletions. Thus a universal list guarantee requires \(t<L\lfloor M_b(k)/2\rfloor\). Conversely, whenever fully adaptive choice works, a list of at most \(\binom{k}{\max(k-t,0)}\) flats suffices. [Simultaneous erasure](hyperplane-deletion-lists/Green51SimultaneousFlatDeletion.lean) · [List guarantees](hyperplane-deletion-lists/Green51ListsOfSurvivingFlats.lean)

Take \(k=2^{n-1}\) and \(b=1\). The largest budget that always works with fully adaptive choice is \(T_n-1\), where \(T_n\sqrt n/2^n\to1/\sqrt{2\pi}\). For every \(c<1/(4\sqrt{2\pi})\) and all sufficiently large \(n\), a list that works at this budget satisfies
\[
 L(1+\lfloor\log_2 n\rfloor)>c\sqrt n.
\]
The list may depend on every point of the initial set. The finite binomial upper bound and this asymptotic lower bound leave the optimal growth rate open. [Number of required hyperplanes](hyperplane-deletion-lists/Green51NecessaryHyperplaneCount.lean.in) · [Adaptive threshold](AFFINE-DELETION-BUDGETS.md)

To obtain the lower bound, choose an input attaining the worst minimum representation count. Every eligible flat then contains a nonzero direction \(z\) with at most \(M_b(k)\) ordered representations. One point per disjoint pair destroys \(z\). Take the union of these deletion sets over the entire list. For the upper bound, nominate one suitable flat for each possible remainder of the smallest size. [Worst input](hyperplane-deletion-lists/Green51RareDirectionsOnEveryFlat.lean) · [Matching count](AFFINE-DELETION-BUDGETS.md)

In dimension three, four choices are necessary and sufficient to protect a plane after one deletion from any four-point input. In the tetrahedron \(\{0,e_1,e_2,e_3\}\), two distinct three-point remainders have sumsets with exactly two common points. A plane has at least four, so the four remainders require distinct nominees. Independent enumeration confirmed the worst list size across all 70 inputs. [Exact minimum](hyperplane-deletion-lists/Green51FourHyperplaneMenu.lean.in)

## Replay

The finite list and union bounds use the ordinary notebook checker. The comparison with the full adaptive budget uses the pinned TCSlib dependency of the half-density multiplicity proof.

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51ListsOfSurvivingFlats
work=$(mktemp -d)
lake env python3 "$NOTEBOOK/research/green/affine-sum-multiplicity/replay-affine-multiplicity" \
  "$TCS" "$work/bonami" --notebook "$NOTEBOOK" \
  --modules Green51NecessaryHyperplaneCount Green51FourHyperplaneMenu
```
