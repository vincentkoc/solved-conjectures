# Unconditional shifted quadratic Jones fields

Fix a finite set \(A\) of nonnegative shifts. At every sufficiently large odd \(t\), the splitting field of the product of
\[
 X^2+X+2(2^{t+2a}+1)/3,\qquad a\in A,
\]
has degree \(2^{|A|}\) over \(\mathbb Q\), and the restriction action is the full product of the permutation groups on the separate pairs of roots. For \(A=\{0,3\}\) the common degree is exactly 2 at \(t=1\) and exactly 4 at every other positive odd exponent. The degree-two result removes the unary specialization hypothesis in the earlier arbitrary-degree theorem. The canonical first- and second-kind prime-chain infinitude questions remain open. [Arithmetic theorem](CunninghamJonesUnconditionalQuadratics.lean) · [Exact six-step classification](CunninghamJonesShiftSixClassification.lean) · [Earlier arbitrary-degree theorem](ShiftedSplittingFields.md) · [Pinned DeepMind declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Jones’s paper](https://arxiv.org/abs/1104.1579)

The [arbitrary-degree specialization](https://github.com/vincentkoc/solved-conjectures/pull/1146) used Dèbes’s theorem on the arithmetic side. Here the discriminants give the arithmetic conclusion directly.

The common degree is already \(2^{|A|}\) for every sufficiently large integer parameter \(u\) in the family \(X^2+X+2(4^a u+1)/3\). The discriminants are \(-(8\cdot4^a u+5)/3\). An odd product is negative. For a nonempty even subfamily the product of the numerators is an even-degree polynomial \(P\) with square leading coefficient. Each linear factor has its own simple zero, so \(P\) is not a polynomial square. Cancelling successive leading terms produces \(Q\in\mathbb Q[X]\) with \(\deg(P-Q^2)<\deg Q\). After clearing a fixed common denominator, the remainder is eventually smaller than the gap to another integral square. Equality would force the nonzero remainder to vanish. This is the elementary Runge argument for integral points on an even-degree hyperelliptic curve. [Polynomial approximation](CunninghamJonesSquareRootAtInfinity.lean) · [Integral square gap](CunninghamJonesIntegralSquareGaps.lean) · [Discriminant products](CunninghamJonesDiscriminantIndependence.lean) · [Gajović and Müller, Appendix A](https://arxiv.org/pdf/2307.15781)

For the field degree, write a square root over a quadratic extension as \(x+y\sqrt d\). If its square belongs to the base field, then \(xy=0\). A square relation after adjoining the next discriminant gives a relation among the old discriminants, possibly with the new one included. Induction doubles the field degree at each step. [Quadratic presentation](CunninghamJonesDiscriminantExtension.lean) · [Joint degree](CunninghamJonesQuadraticBankDegree.lean)

For the shifts \(0,3\), a square product at an integer \(u\ge0\) gives \(y^2=(8u+5)(512u+5)\). Then \((1024u+325)^2-(16y)^2=99225\), which gives \(u\le48\) by comparing adjacent squares. The remaining values give exactly \(u=0,2\). The Jones parameters \(u=2^t\) retain only \(t=1\). A separate count over \(1\le u\le100{,}000\) for offsets \(0,1,3,5\) found degree 16 throughout except for degree 8 at \(u=2\). [Finite square certificate](CunninghamJonesExceptionalShiftPair.lean) · [Common field at the exceptional point](CunninghamJonesCoincidentQuadratics.lean)

Lean 4.33.1 independently rebuilt and kernel-replayed 67 notebook modules. All 282 recursively resolved upstream sources matched the pinned revision. The development and independent builds checked the same 57 named declarations and the exact specializations against the pinned Jones predicates. The 181 axiom reports used only `propext`, `Classical.choice`, and `Quot.sound`. 2 reports were axiom-free.

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesShiftSixClassification)
~~~

Codex assisted with the formalization.
