# The full point group of a symmetric fixed-path Steiner system

Among the symmetric point-isomorphism classes in the fixed-path construction, the proportion whose full point group consists of the identity and one involution fixing exactly half the points tends to one. This is a conditional proportion over **ordinary isomorphism classes**. A symmetric class receives one vote, whatever the size of its automorphism group. [Point-group criterion](Erdos722HalfInvolutionCarrier.lean) · [canonical systems](Erdos722FixedPathInvolutions.lean) · [limits](Erdos722SymmetricClassLimit.lean)

Fix the path matching on the affine Steiner quadruple system with $n=2^d$ base points, $d\ge3$. Choose any of the 55,296 labelled Latin cubes of order four independently on each of its $B=\binom n3/4$ blocks. Every resulting design is an $S(3,4,4n)$ of binary incidence rank $4n-d-1$. Two designs represent the same class exactly when a permutation of the $4n$ points carries one block set to the other. The earlier rigidity theorem identifies all such isomorphisms with translations in the four-point fibres. [Construction and earlier enumeration](ExactPathTranslationCount.md)

Write $C_{\rm sym}$ for the number of symmetric classes, $C_{\rm half}$ for the number with the half-fixing involution as their entire nonidentity group, and $C_{\rm rig}$ for the remaining classes with trivial group. Put
\[
q=d-1,\quad G=4^n,\quad T=55296^B,\quad h=\binom{n/2}3/4,\quad
H=(55296\cdot1536)^h5760^{B-2h},\quad S=2(n-1)3^{n/2}H .
\]
Here $H$ counts the fillings fixed by a specified translation whose zero fibres form a hyperplane, and $S$ sums over all such translations. For $q\ge5$ the proof gives
\[
1-2^{-q}\le\frac{G C_{\rm half}}{2S}
\le\frac{G C_{\rm sym}}{2S}\le1+2^{-q}.
\]
In particular $C_{\rm half}/C_{\rm sym}\to1$. At 256 points the proportion is at least $31/33$ and the construction contains a rank-249 system of the specified type. At every base order $n\ge8$ there is also the finite bound
\[
2^{\lfloor B/32\rfloor}G(C_{\rm sym}-C_{\rm half})
 \le 2(16^n+2\cdot4^n)H .
\]
The first correction for the rigid count has the opposite sign to the correction for the total class count, with $(T-G C_{\rm rig})/S\to1$. [Finite exceptional count](Erdos722ExceptionalSymmetries.lean) · [rigid count](Erdos722RigidFirstCorrection.lean)

## Why a second symmetry is rare

For two distinct nonzero translations $t,u$ let $F(t,u)$ count common fixed fillings. For **any** matching, $2^{\lfloor B/32\rfloor}F(t,u)\le H$. The local restrictions are independent across blocks, so these counts multiply. If a common filling exists, each translation's zero fibres form an empty set or an affine flat. The earlier single-translation bound handles a flat of size at most $n/4$. Two different hyperplanes leave at least $\lfloor B/32\rfloor$ blocks inside the first but outside their intersection. The first translation acts trivially on those blocks, and the second restricts the cube choices. [Product over blocks](Erdos722JointFillingProduct.lean) · [distinct hyperplanes](Erdos722DifferentHyperplanePair.lean) · [uniform pair bound](Erdos722SecondTranslationGap.lean)

If the two zero hyperplanes coincide, the zero fibres of $t+u$ contain that hyperplane. The sum is nonzero, so its zero set must equal the hyperplane as well. At each moving fibre the two directions are linearly independent. On a block meeting the hyperplane twice, two independent directions leave exactly **576** labelled cubes, against 5,760 for one direction. Permuting the four graph coordinates and changing bases reduces the common fixed cubes to the tables $Q(x,y,z)=L(x,y)\mathbin{\rm XOR}z$, with $L$ a Latin square of order four. Normalizing the first row gives 24 tables and there are 24 output relabellings. [Local bijection](Erdos722TwoAxisCubeCount.lean) · [square count](Erdos722FourSymbolSquares.lean) · [common hyperplane](Erdos722CommonHyperplanePair.lean)

For a filling with $m$ nonidentity motions the ordered-pair count is $m(m-1)$. This charges every filling with multiple nonidentity motions. A filling with one motion of a different fixed-point count is charged to the smaller-flat term. Orbit–stabilizer weights each filling by $(m+1)/G$ to recover classes. A typical symmetric orbit therefore has $G/2$ fillings, which gives the factor of two in the main term. [Incidences](Erdos722PathMotionMoments.lean) · [orbit weights](Erdos722SelectedClassMass.lean) · [finite inequalities](Erdos722SymmetricClassSandwich.lean)

As an independent arithmetic check at $n=8$, enumerate the 55,296 cubes and classify each ordered pair of shifts in one fibre by the five types $(0,0),(a,0),(0,a),(a,a),(a,b)$ with $0\ne a\ne b\ne0$. Their multiplicities are $1,3,3,3,6$. The 625 four-coordinate patterns give fourteen different local counts. Summing the products over the fourteen affine blocks for all $5^8$ patterns on the base gives ordered joint mass $328514152338822143046552760866815002657361888280576$. With $M_1=128459966017585394342398094566562276856231701942410149888$ single incidences, $E=4436089748218000084283400253410834197942410149888$ off-hyperplane incidences and this ordered joint mass $M_2$, the finite inequalities give $C_{\rm half}/C_{\rm sym}\ge 1-(M_2+2E)/M_1>0.99999737$ at order 32. These last numerical evaluations are independent enumeration checks. The Lean bound above applies from order 256.

## Attribution and scope

Zinoviev and Zinoviev supplied Construction II. The enumeration of systems by binary rank and the count of order-four quasigroups also have prior literature. The preceding notebook results gave prescribed examples, generic rigidity, and a first correction to the total number of classes. A single fixed-point sum weights a filling once per nonidentity motion. The joint count here separates classes with one motion from classes with several. The result concerns this fixed matching and does not enumerate all systems of the same order or rank. Historical priority for this conditional law is unestablished. [Construction II](https://www.moi.math.bas.bg/oc2013/a33.pdf) · [enumeration by rank](https://www.sciencedirect.com/science/article/pii/S0012365X20300352) · [Krotov and Potapov](https://arxiv.org/abs/0912.5453) · [prescribed groups](https://github.com/vincentkoc/solved-conjectures/pull/428) · [generic rigidity](https://github.com/vincentkoc/solved-conjectures/pull/472) · [exact total](https://github.com/vincentkoc/solved-conjectures/pull/485)

DeepMind's statement asks for existence for all sufficiently large admissible orders at every $1\le r<k$. Here $r=3$, $k=4$, and the orders are $4\cdot2^d$. The blocks and their unique triple extensions use the upstream predicate directly. Live issue and PR searches found work on other parameters and general decompositions, with no matching conditional point-group count. [Pinned target](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [other Steiner parameters](https://github.com/google-deepmind/formal-conjectures/pull/3700) · [Left to Solve](https://www.lefttosolve.com/p/Erdos722.erdos_722) · [Open Math Agents assembly](https://github.com/lefttosolve2/open-math-agents/pull/35115)

In the pinned Lean 4.33.1 Lake environment, pass `Erdos722RigidFirstCorrection` to the [notebook replay runner](../../../scripts/replay-research). The closure has 193 notebook modules. The new proof adds 23, with 83 public declarations. Four are axiom-free and the others depend only on a subset of `propext`, `Classical.choice` and `Quot.sound`. A direct import of the pinned statement checks 28 comparisons, including the 32-point decomposition and the 256-point existence and normalization bounds.
