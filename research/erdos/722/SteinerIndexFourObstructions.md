# Index-four subgroups of maximal fixed-path Steiner quadruple systems

Fix $d\ge3$, $n=2^d$ base points, and the notebook’s path matching in the four-fibre construction. Every filling gives a labelled $S(3,4,4n)$ on the same points. Take **any** filling $a$ whose full point automorphism group $G$ has the maximal order $4^{d+1}$. Put $N=2^{d+1}=2n$, so $|G|=N^2$. Write $A$ for the set of index-four subgroups of $G$ and $R$ for those equal to $G\cap\operatorname{Aut}(b)$ for some filling $b$ of this path. The competing filling may change every transversal table. [Canonical finite sets](Erdos722LabelledPlaneCensus.lean) · [maximal_plane_census](Erdos722SteinerIndexFourObstructions.lean)

The fraction of index-four subgroups obtained this way satisfies
\[
  \frac{1}{64N}\ \le\ \frac{|R|}{|A|}\ <\ \frac{15}{N}.
\]
Thus the attainable fraction has order $1/N$ and tends to zero uniformly, even if the maximal centre is chosen independently in every dimension. [Finite bounds](Erdos722IndexFourFractionBounds.lean) · [uniform limit](Erdos722SteinerIndexFourObstructions.lean)

## What is counted

* The denominator satisfies $6|A|=(N^2-1)(N^2-2)$. Every index-four subgroup is the kernel of a surjection from the centre’s binary motion space to $\mathbb F_2^2$. An ordered pair of distinct nonzero characters gives such a surjection. Exactly six ordered presentations yield a given kernel, one for each invertible change of the two output coordinates. [All quotients](Erdos722EveryPlaneQuotient.lean) · [six presentations](Erdos722SixQuotientPresentations.lean) · [denominator](Erdos722IndexFourDenominator.lean)
* An explicit excluded subset $F\subseteq A\setminus R$ has $6|F|=(N-1)(N-2)(N-4)(N-8)$. These are the quotients whose four scalar coefficient rows are linearly independent. This condition is unchanged by the six possible output coordinate systems. Further exclusions can occur among the remaining subgroups. [Independent row count](Erdos722IndependentRowFrames.lean) · [invariance and exact count](Erdos722FourRowOrbitCount.lean)
* Each of the $n(n-1)(n-2)/24$ affine base blocks gives a different member of $R$. Every one occurs as the **entire labelled automorphism group** of another $S(3,4,4n)$ obtained by editing exactly one transversal table of $a$. [One-edit construction](Erdos722OneShearEdit.lean) · [distinct point groups](Erdos722BlockIndexedPointGroups.lean)

With 32 points, $|A|=10{,}795$, $|F|=3{,}360$, and the one-edit construction gives 14 distinct subgroups. The checked bounds are $14\le|R|\le7{,}435$. At 64 points the corresponding three counts are 174,251, 104,160 and 140. [Small-parameter specialization](Erdos722SteinerIndexFourObstructions.lean)

## Why four independent rows are excluded

The barycentric motion parameters at a maximal centre are $v_i\in\mathbb F_2^2$ for $d+1$ indices $i$. A two-character quotient $L(v)$ has four rows, two for each of the two scalar components of $v$. Independence says that evaluating these rows on one scalar field $z$ gives all 16 possible outputs. A local Latin table reads the scalar field only at the three input sites of its block, giving at most eight observations. Some field with zero local observations therefore has nonzero quotient output in at least one fibre direction. [Scalar probes](Erdos722BinaryScalarProbes.lean)

Suppose a filling cut out exactly $\ker L$. Some block would have a proper period condition containing $\ker L$. Its image in the four-element quotient contains the nonzero direction just found, so that proper local condition is the inverse image of a single binary line. The order-four Latin property forces every such binary local character to vanish in one common nonzero fibre direction. Four independent rows, however, make $L$ surjective even on scalar fields confined to that direction. This contradiction excludes the intersection for every competing filling. [Local quotient line](Erdos722TwoCharacterLocalLine.lean) · [four-row exclusion](Erdos722FourRowExclusion.lean) · [labelled subgroup transfer](Erdos722ForbiddenPointGroupPairs.lean)

## A different reachable subgroup on every block

In binary fibre coordinates, use the Latin operation
\[
 q(x,y,z)=(x_1+x_2+y_1+z_2,\;x_2+y_1+y_2+z_1).
\]
At each input it acts by an invertible linear map followed by a translation. Its difference from the usual sum $x+y+z$ is the surjective two-bit map $(x_2+z_1+z_2,\;y_1+z_1+z_2)$. Translating the three inputs preserves this difference precisely on its kernel. Install the table on one block. The untouched blocks through an exterior point force every automorphism to belong to the centre’s motion group, and the edited table imposes the two equations. [Latin operation and period computation](Erdos722ThreeSiteLatinShears.lean) · [full-group proof](Erdos722OneShearEdit.lean)

To recover the edited block from the group, test a scalar field in each of the two coordinate directions of the fibre. Both quotient outputs vanish exactly when the scalar field vanishes on the three input sites. These scalar tests recover the fourth site as well. A point evaluation factoring through the three inputs sends the constant field one to one. Over $\mathbb F_2$ the only such linear functionals are the three coordinates and their sum, which are the four evaluations on the block. Coordinate fields distinguish different cube points. This proves injectivity on the actual set of blocks. [Recovery of all four sites](Erdos722ScalarKernelSites.lean) · [block count](Erdos722BlockIndexedPointGroups.lean)

## Sources, scope and checks

Zinoviev and Zinoviev give the underlying four-fibre construction. Krotov and Potapov classify order-four quasigroups, and McKay and Wanless enumerate small Latin hypercubes. The earlier notebook results give group orders on edit spheres and the exact index-two subgroup spectrum. The index-four estimate here concerns full point groups and intersections on a fixed labelled carrier within that construction. Historical priority for this refinement is unestablished. [Construction II](https://www.moi.math.bas.bg/oc2013/a33.pdf) · [Krotov and Potapov](https://arxiv.org/abs/math/0701519) · [McKay and Wanless](https://users.monash.edu.au/~iwanless/papers/hypercubesSIAM.pdf) · [edit spheres](https://github.com/vincentkoc/solved-conjectures/pull/529) · [index-two spectrum](https://github.com/vincentkoc/solved-conjectures/pull/540)

The pinned DeepMind statement asks for all sufficiently large admissible orders for every $1\le r<k$. Keevash proved this existence theorem. Here the canonical predicate is specialized to $r=3$, $k=4$ and $4\cdot2^d$ points. The additional statements concern the automorphisms of these particular designs. DeepMind’s small-parameter automorphism issue concerns $S(6,7,23)$. Live DeepMind and Open Math Agents searches found no matching index-four theorem. [Pinned problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Keevash](https://arxiv.org/abs/1401.3665) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/3700) · [Left to Solve](https://www.lefttosolve.com/p/Erdos722.erdos_722) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/17505)

An independent finite enumeration at 32 points used all 55,296 labelled Latin tables. Computing the annihilators of their translation periods and pulling them back along the 14 base blocks produced 1,520 distinct index-four kernels from individual tables. Pairs of index-two constraints on different blocks produced 750 kernels. Their union had size 1,646 and contained all 14 shear kernels. It was disjoint from all 3,360 independent-row kernels. The number 1,646 is a finite computation. The formal bound at 32 points is the interval above.

Nineteen new modules passed strict compilation twice on pinned Lean 4.33.1 with byte-identical objects. The independently replayed closure comprises 202 notebook modules. Of 101 public declarations, two are axiom-free. All others use only a subset of `propext`, `Classical.choice` and `Quot.sound`. The host audit checked the exact conjecture signature and 21 further predicates, hypotheses, specializations or finite cases. From the pinned Lake environment, run the [notebook replay script](../../../scripts/replay-research) with entry module `Erdos722SteinerIndexFourObstructions`.
