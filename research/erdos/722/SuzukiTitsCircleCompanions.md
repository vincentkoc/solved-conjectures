# A Suzuki–Tits and a classical circle design on the same points

Let \(m\ge1\), \(q=2^{2m+1}\), and prescribe any one of \(q^2+1\) labels. There are two distinct Steiner systems \(S(3,q+1,q^2+1)\) on those labels whose common blocks are exactly the \(q(q+1)\) circles through the prescribed point. Each system has \(q(q^2+1)\) blocks in total. Away from that point, any block of one and any block of the other share at most \(2\sqrt{2q}+4\) points. At \(q=8\) the two systems with nine-point blocks on 65 labels share exactly 72 blocks out of 520 each. At \(q=32\) the common pencil has 1,056 blocks, and two off-pencil blocks of size 33 share at most 20 points. [Theorem on finite labels](Erdos722LabelledSuzukiCompanions.lean) · [Exact common blocks](Erdos722ExactSharedCirclePencil.lean) · [Quantitative intersection bound](Erdos722OrdinaryCircleIntersections.lean)

The two designs are the classical inversive plane from the elliptic quadric and the inversive plane of the Suzuki–Tits ovoid. Tits constructed the latter in 1962. The contribution here is the checked common labelling, exact block intersection and quantitative mixed-circle estimate. These systems occupy the rank-three, \(k=q+1\), \(n=q^2+1\) part of the pinned problem. Both block size and ground set vary in the family. Keevash's general theorem concerns every fixed admissible \(r,k\) and all sufficiently large admissible orders. [Tits](https://doi.org/10.1007/BF01650065) · [Pinned Erdős statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean)

## Constructing the blocks

Use an affine pair \((x,y)\in\mathbf F_q^2\) and one point at infinity. Put \(\theta=2^{m+1}\), so applying \(z\mapsto z^\theta\) twice gives squaring. In the same affine chart the two graphs have heights
\[
 Q(x,y)=x^2+xy+y^2,\qquad N(x,y)=x^{\theta+2}+xy+y^\theta.
\]
A circle is a plane section with \(q+1\) points. For either height \(H\), a plane has affine equation \(c+ux+vy+wH(x,y)=0\) and contains the point at infinity exactly when \(w=0\). The circles through infinity are precisely the affine lines with infinity adjoined. Triangular translations and reversal of the four projective coordinates move every point to infinity while preserving the plane equations. The unique line through two affine points then gives unique triple coverage. [Norm and reversal identities](Erdos722TitsGraphNorm.lean) · [Plane action](Erdos722ReversibleCircleGraphs.lean) · [Triple coverage](Erdos722PointedGraphDesign.lean)

## Comparing the finite sections

On an ordinary classical circle, the equation in a vertical column is \(y^2=L(x)y+Q_0(x)\), with \(L(x)=x+b\) and \(\deg Q_0\le2\). Repeated squaring writes \(y^\theta=A_0(x)y+B_0(x)\), with degrees at most \(\theta-1\) and \(\theta\). On a Suzuki–Tits circle the second equation thus becomes \(A(x)y=B(x)\), where \(\deg A\le\theta\) and \(\deg B=\theta+2\). The polynomial \(B^2-LAB-Q_0A^2\) has degree exactly \(2\theta+4\). Each common point consumes one unit of root multiplicity. A column with \(A(x)=B(x)=0\) consumes at least two and contains at most two points. [Reduction on a circle](Erdos722MixedCircleRows.lean) · [Row multiplicities](Erdos722TwistedCircleResultant.lean) · [Degree calculation](Erdos722MixedSectionDegree.lean)

To exclude even a single common ordinary circle, use the two ordinates \(y\) and \(y+L(x)\) in every occupied classical column. If the whole circle passed the second equation, then every occupied \(x\) would satisfy \(L(x)^\theta=(x+v)L(x)\). This nonzero polynomial has degree \(\theta\), so the circle would have at most \(2\theta\) points. For every \(m\ge1\), \(2\theta\le q<q+1\). This also covers \(q=8\), where the mixed-section degree estimate alone would allow a common block. [Column obstruction](Erdos722ExactSharedCirclePencil.lean) · [Shared pencil size](Erdos722PointedOvoidComparison.lean)

## Replay

From the pinned Formal Conjectures Lake environment, pass `Erdos722LabelledSuzukiCompanions` to the notebook's `scripts/replay-research`. Lean 4.33.1 independently replayed all 23 notebook modules and checked 24 import edges. The 14 new objects matched their development copies byte for byte. Both audits agreed on the compiler inventory, 60 new named declarations, 15 prior declarations and 15 typed comparisons. The new declarations use only the standard axioms. The canonical host retains its placeholder in the separate comparison.
