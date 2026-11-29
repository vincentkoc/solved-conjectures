# Which uniform-translation groups can occur in four-fibre Steiner fillings?

Fix a maximal filling of the four-fibre path construction on $4\cdot2^d$ labelled points, $d\ge3$. Its point automorphisms are affine fields $f:X\to\mathbb F_2^2$ in the chosen fibre coordinates, where $X=\mathbb F_2^d$. Keep the paths and the base blocks fixed. One edit replaces one block's ternary Latin table. We classify all subgroups of this maximal group that contain the four constant fields and occur as the **entire point automorphism group** of an edited filling. The same formula gives the minimum cost of realizing just the intersection with the original group. [Spectrum and the two exact minima](Erdos722UniformPointGroupSpectrum.lean)

## The criterion

Write $f(x)-f(0)=(\lambda(x),\mu(x))$. A row $(x,y)\in X^2$ reads $\lambda(x)+\mu(y)$. For $W\le X^2$, let $H_W$ consist of all fields on which every row in $W$ vanishes. The attainable groups are exactly the $H_W$ for which $W$ is spanned by its rows of the forms $(x,0)$, $(0,x)$ and $(x,x)$. Every attainable group specifies its $W$ uniquely. The index of $H_W$ in the starting group is $2^{\dim W}$. [Slope pairing and separation](Erdos722ThreeColourSlopePairing.lean) · [index and subgroup on the original point labels](Erdos722RowPermutationGroups.lean)

Let $U_1,U_2,U_3\le X$ be all the directions occurring in $W$ in these three respective forms. Their pairwise intersections are the same space $K$. Put $r_i=\dim U_i$ and $k=\dim K$. For an attainable $W$, $\dim W+k=r_1+r_2+r_3$. Its minimum edit count is
\[
\begin{cases}
 \lceil r_1/2\rceil+\lceil r_2/2\rceil+\lceil r_3/2\rceil, & k=0,\\
 \lceil\dim W/2\rceil, & k>0.
\end{cases}
\]
For example, take three different coordinate lines in $X=\mathbb F_2^3$ and prescribe one in each colour. The resulting group has index eight and requires three edits. Each colour needs a table of its own. For a presentation by arbitrary generating spaces $A,B,C$, the actual first-colour space is $A+(B\cap C)$, with cyclic formulas for the others. This normalization matters in applying the formula. [Pure directions](Erdos722ThreeColourDirections.lean) · [rank identity](Erdos722ThreeColourRowRank.lean) · [common space](Erdos722CanonicalSlopeAxes.lean)

## Why the minimum is attainable

Uniform translations force every changed table, in the coordinates of the starting filling, to commute with diagonal translation. Its period space reads either no slope, one slope, two slopes of one colour, or the two components along one direction. Thus every local equation is pure and each table has capacity two. When $K=0$, a two-component test would force a direction in $K$. All effective edits therefore belong to disjoint piles, one per colour, which gives the three separate ceilings. [Local classification](Erdos722TableSlopeTests.lean) · [global survivor equations](Erdos722UniformSurvivorRows.lean) · [disjoint charges and lower bound](Erdos722ThreeColourEditLower.lean)

For the construction, split off $K$ using one common complement in $X$. Cover the remaining directions in each colour by planes and single directions. Ordinarily one full-vector test per basis vector of $K$ supplies its two independent equations. If separate rounding wastes an edit and $K\ne0$, reserve one line of $K$ and include it in two odd-dimensional colour covers. These two colours together enforce both components on the reserved line. The other common basis directions each take one edit. The enlarged spaces intersect in dimension at most one, so their prescribed planes are distinct. Translating those planes off the origin and placing the remaining requests by Hall's theorem preserves an anchor which controls the full point group. [Common-line construction](Erdos722SharedColourLine.lean) · [placement of the three covers](Erdos722ThreeColourPlanePlacement.lean) · [upper bound](Erdos722PureSlopeConstruction.lean)

## A finite check at 32 points

An independent enumeration tested every one of the 2,825 subspaces of the six-dimensional row space. It enumerated all row-permutation squares of order four, retained the 112 diagonal-equivariant Latin cubes, and computed their 16 distinct period spaces. Starting with all slope pairs, it processed each affine base block once. For every old survivor set and each permitted local period space, it retained the least number of edits producing their intersection. The seven blocks avoiding the origin and the full list of fourteen blocks gave identical minima. The pure-generation criterion accepted precisely the 1,090 attainable spaces and excluded the other 1,735.

| Minimum edits | 0 | 1 | 2 | 3 |
| --- | ---: | ---: | ---: | ---: |
| Distinct labelled subgroups | 1 | 49 | 514 | 526 |

These counts distinguish subgroups on the fixed point labels. The general lower and upper bounds are Lean theorems for every $d\ge3$. The finite enumeration provides a separate check.

## Scope and sources

The designs satisfy the pinned predicate `Finset.IsBlockDesign 3 4` at orders $4\cdot2^d$. DeepMind's `Erdos722.erdos_722` asks for every $1\le r<k$ and all sufficiently large admissible orders. Keevash proved that general existence theorem. Zinoviev and Zinoviev give the underlying quadrupling construction. Krotov and Potapov classified order-four Latin hypercubes, and Krotov, Gorkunov and Potapov studied their autotopies. The earlier notebook determined distances for two independent colours. Historical priority for this labelled-family classification is unestablished. [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean) · [Keevash](https://arxiv.org/abs/1401.3665) · [Construction II](https://www.moi.math.bas.bg/oc2013/a33.pdf) · [Latin hypercubes](https://doi.org/10.1137/070697331) · [autotopies](https://arxiv.org/abs/1903.00188) · [two-colour distances](SteinerTwoColourEditDistances.md)

The DeepMind discussion of automorphism obstructions concerns $S(6,7,23)$. Its large-Steiner-systems contribution concerns high strength. The live Left to Solve target and Open Math Agents reductions concern existence. [DeepMind obstruction](https://github.com/google-deepmind/formal-conjectures/issues/3700) · [large systems](https://github.com/google-deepmind/formal-conjectures/pull/3524) · [Left to Solve](https://www.lefttosolve.com/p/Erdos722.erdos_722) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/17505)

From the pinned Formal Conjectures checkout, run `lake env python3 "$NOTEBOOK/scripts/replay-research" Erdos722UniformPointGroupSpectrum`.

Lean 4.33.1 built the 17 new modules twice with identical object hashes. The clean build verified 217 earlier dependency objects against their source and object hashes. Independent exact-name kernel replay passed for all 234 notebook modules and the pinned Erdős 722 module. The separate audit checked 110 new declarations, constructors and recursors plus four imported results. All 114 reports used only subsets of `propext`, `Classical.choice` and `Quot.sound`. Nine signature and boundary checks included the full three-coordinate-line example and a direct comparison to the pinned general declaration. That general declaration has a proof placeholder at this pin. The new proofs are independent of it.
