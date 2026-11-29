# Optimal affine sum multiplicity at half density

For \(A\subseteq\mathbb F_2^n\), let \(r_A(z)=|\{x\in A:z+x\in A\}|\). Write \(M_b(n,k)\) for the largest integer \(v\) such that every \(k\)-element set admits a nonempty affine flat of codimension at most \(b\) on which \(r_A\ge v\). The same guarantee holds for inputs with at least \(k\) points by taking a subset. For every fixed \(b\ge1\),
\[
  M_b(n,2^{n-1})=\Theta_b(2^n\log n/n).
\]
The estimates below hold simultaneously for all \(b\ge1\) and all sufficiently large \(n\):
\[
  2^n\lfloor\log_{16}n\rfloor < 8n M_b(n,2^{n-1}),\qquad
  n M_b(n,2^{n-1})\le 8b(1+\lfloor\log_2 n\rfloor)2^n.
\]
[Extremal theorem](affine-sum-multiplicity/Green51OptimalAffinePopularity.lean.in) · [Finite definition](affine-sum-multiplicity/Green51AffineMultiplicityGuarantee.lean)

## Lower bound

First take a subset of size exactly \(2^{n-1}\). If every affine hyperplane contains a direction with \(r_A(z)\le m\), the rare directions affinely span the cube. Fixing one of them, \(v\), gives a basis \(v+w_i\) with each \(w_i\) also rare. Translation by a rare direction agrees with the balanced membership sign at at most \(2m\) points. Consequently translation by \(v+w_i\) changes that sign at at most \(4m\) points. In the new coordinates the Kahn–Kalai–Linial influence bound forces a coordinate with influence greater than \(\lfloor\log_{16} n\rfloor/(2n)\). This proves the strict lower estimate already for \(b=1\). [Rare directions](affine-sum-multiplicity/Green51AffineRareFrame.lean) · [Boolean influence estimate](affine-sum-multiplicity/Green51LogarithmicCoordinateInfluence.lean.in) · [Affine hyperplane](affine-sum-multiplicity/Green51LogarithmicAffineHyperplane.lean.in) · [Kahn, Kalai and Linial](https://www.ma.huji.ac.il/~kalai/kkl.pdf)

## Upper bound

Use \(q=2^s\) rows, each with \(s\) key bits and one data bit. Select the row of largest key, breaking ties by the smallest index, and include the point when the selected data bit is zero. Complementing all data bits is an exact anti-period. Any given row wins on at most \(2/q\) of the input. A winning key below the maximum possible value can be increased by one and moved to any of the \(q\) positions. The resulting unique winner identifies that position and recovers the original keys. The top-key event contributes at most \(1/q\). [Selection count](affine-sum-multiplicity/Green51PrioritySelectionCount.lean) · [Exact balance](affine-sum-multiplicity/Green51PriorityBitFlips.lean)

A codimension-\(b\) affine flat contains a direction at Hamming distance at most \(b\) from the anti-period. A pair at that direction must select an affected row at one of its two endpoints. A union bound gives \(q r_A(z)\le4b\,2^n\). Padding with unused coordinates permits every dimension and gives the displayed upper bound with one set for all \(b\). In dimensions 4 and 12, independent enumeration of all 8,220 affine hyperplanes gave largest minimum multiplicities of 6 and 800 respectively. [Flat intersection](affine-sum-multiplicity/Green51NearAffineDirections.lean) · [Counterexamples](affine-sum-multiplicity/Green51PriorityAddressCounterexample.lean)

Sanders proves a popular linear subspace of dimension proportional to \(n\) at fixed positive input density. His result on ordinary sumsets near density one half gives codimension one. Here the input density is one half and the popularity threshold varies with \(n\) at fixed affine codimension. The influence estimate is classical. The Lean proof uses the Bonami fourth-moment inequality from TCSlib and supplies the Fourier truncation, the change of basis and the representation estimates. [Sanders on popular differences](https://arxiv.org/abs/0807.5106) · [Sanders on density one half](https://arxiv.org/abs/1003.5649) · [Pinned TCSlib proof](https://github.com/Shilun-Allan-Li/tcslib/blob/0fbb65f2072e5cea340e1f69e0bdcd57cd56945b/TCSlib/BooleanAnalysis/Hypercontractivity/Cube/Bonami.lean) · [Pinned Green 51 statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

## Replay

Use Lean 4.33.1 in the pinned Formal Conjectures checkout. Set `NOTEBOOK` to this notebook root and `TCS` to the TCSlib source root at the commit linked above. The driver verifies SHA-256 before and after the port, independently kernel-replays the four external modules, and runs the notebook checker on the theorem’s import closure. The port removes one unused import, uses the pinned Mathlib imports and updates the two proofs that an injective coordinate embedding preserves degree. [Replay driver](affine-sum-multiplicity/replay-affine-multiplicity)

```sh
work=$(mktemp -d)
lake env python3 "$NOTEBOOK/research/green/affine-sum-multiplicity/replay-affine-multiplicity" \
  "$TCS" "$work/bonami" --notebook "$NOTEBOOK"
```
