# Projective cube bounds for four binary relations

Let $D$ be a finite set of directions over $\mathbb F_2$. Suppose that $|D|-\operatorname{rank}(D)\le4$, and that its shortest odd zero-sum subset has size $g$. Put
$$
W(g)=g-2\left\lfloor\frac{\lfloor g/3\rfloor+2}{3}\right\rfloor .
$$
There is a linear map to an even-dimensional projective cube of width at least $W(g)$ that takes every direction to a generator. Here the width is one more than the dimension, and the generators are the unit vectors and their sum. All smaller odd widths occur as graph homomorphism targets. The bound has leading term $7g/9$. [Linear target and smaller dimensions](projective/Green51FourRelationTargets.lean)

The bound is attained for every $g=6s+3$. In those dimensions the odd Fano subdivisions from the preceding note admit no vertex map into any higher even-dimensional projective cube. At $g=9$ the guaranteed width is seven and the example attains it. [Sharp examples](projective/Green51FourRelationSharpness.lean) · [Odd Fano subdivisions](ODD-FANO-SUBDIVISIONS.md)

## Eight odd relations

The kernel of the matrix with columns $D$ has dimension at most four. An odd relation makes the sum of its coefficients a nonzero linear form on that kernel. Its odd solutions are an affine space of dimension at most three, which can be parametrized by eight binary triples, with repetitions in lower dimensions. Each direction therefore contributes an affine Boolean function on eight rows. The sixteen possibilities are the two constants and the indicators of fourteen affine planes. The minimum row sum is $g$. [Parametrization](projective/Green51OddRelationCharts.lean) · [Shortest support](projective/Green51MinimumDirectionSupports.lean)

A bin is a set of columns whose sum modulo two is one in every row. Its complement assigns one to directions outside the bin and zero to those inside. This assignment annihilates all relations, so it extends to a linear cut on the ambient space. A partition into $k$ such bins gives $k$ cuts, with exactly one missed cut at each direction. In matroid terms the bin packing is related to packing circuits through a distinguished element. Seymour characterizes the matroids satisfying the integral max-flow min-cut property for all capacities by an excluded dual Fano minor. [Cut extension](projective/Green51MinimumDirectionSupports.lean) · [Seymour, 1977](https://www.sciencedirect.com/science/article/pii/0095895677900314)

## Splitting columns

Suppose two distinct occupied nonconstant columns never meet on a minimum row. Replace one copy of each by their sum modulo two. Each row loses zero or two. All row sums are odd, so the minimum stays fixed, and any packing after the replacement lifts to one before it. Each replacement reduces the number of columns. At termination each pair of distinct occupied nonconstant columns meets on a minimum row. At most one plane in each parallel pair can remain. [Splitting and termination](projective/Green51FourDimensionalPacking.lean)

For each of the seven plane directions we can now record absence or one of its two orientations. Lean verifies affine relabelings reducing all $3^7=2187$ profiles to twenty representatives. Positive weights make a proper inclusion of incidence rows strictly increase the row sum. When a plane pair meets in only one inclusion-minimal row, that row must have minimum weight. Comparing two such forced rows against two alternatives rules out the remaining nonconcurrent profiles. If more than one plane direction survives, all seven chosen planes pass through a common point. The incidence equations on the other seven rows force all seven weights to agree. [Representative certificates](projective/Green51PlaneRepresentatives.lean) · [Finite descent](projective/Green51StablePlaneOrbits.lean) · [Weight equations](projective/Green51BalancedPlaneStar.lean)

With $a$ constant-one columns and $t$ copies of each plane through the common point, $g=a+3t$. Three copies give seven bins by taking all seven Fano lines. One spare copy gives a single bin. Two spare copies give four bins by using the lines avoiding a fixed point and assigning the remaining two occurrences at that point together. The construction supplies $a+3t-2\lceil t/3\rceil$ bins. The case of a single surviving plane direction uses the $g$ constant-one columns. [Line packings](projective/Green51StarLinePacking.lean) · [Terminal cases](projective/Green51TerminalPlanePackings.lean)

## Avoiding sumsets

When the ambient group $G$ is finite, a width $2m+1$ obtained above supplies a set $A\subseteq G$ whose sumset omits every direction in $D$, with
$$
\frac{|A|}{|G|}\ \ge\ \frac12-\frac{\binom{2m}{m}}{2\cdot4^m}.
$$
This follows by pulling back a translate of a Hamming ball. The unrestricted value in Green 51 remains open. [Density theorem](projective/Green51FourRelationAvoidance.lean)

## Replay

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51FourRelationSharpness` in the pinned Formal Conjectures Lake environment.
