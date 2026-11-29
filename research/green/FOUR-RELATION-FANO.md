# Four relations and the Fano obstruction

Let $D\subset G\setminus\{0\}$ be directions in a finite binary vector space. Suppose $|D|\le\dim\langle D\rangle+4$. There is a linear map $G\to\mathbb F_2^2$ that is nonzero on all of $D$ **if and only if** $D$ contains no seven-point Fano plane. Here a Fano plane means $U\setminus\{0\}$ for a three-dimensional linear subspace $U$. This extends the two-coordinate conclusion of the three-relation retraction theorem to its first obstruction. [Classification](fano/Green51FourRelationSumsets.lean) · [Three-relation theorem](FOLDED-CUBE-RETRACTIONS.md)

Mullin and Stanton determined the minimum size of a full-rank binary blocking set. Oxley classified equality, which at critical exponent three gives the Fano plane together with independent coloops. The classification in the first paragraph is the corresponding four-relation case. [Oxley, Chapter III, Theorem 3.4.2](https://ora.ox.ac.uk/objects/uuid%3A7c99a546-32d3-4206-a3a1-25c60fe7cf72/files/m05e3c0de751ad84ff55ab72e27c183f3) · [Published paper](https://doi.org/10.1007/BF02190499)

The maximum density of an $A\subseteq G$ with $(A+A)\cap D=\varnothing$ is exactly $1/8$ if $D$ contains a Fano plane. Otherwise it is at least $1/4$. In particular, if $A$ has density strictly above $1/8$ and the missing directions $D=(A+A)^c$ satisfy the four-relation bound, then $A+A$ contains a **linear** subspace of codimension at most two. [Attained density gap](fano/Green51FourRelationGap.lean) · [Original coset dimension and density](fano/Green51FourRelationSumsets.lean)

For an arbitrary affine coset, sparsity already gives a simple argument at large dimensions. If $|D|<2n$ in dimension $n\ge2$, one half of any hyperplane partition contains fewer than $n$ members of $D$. Their affine span lies in a proper affine hyperplane of that half, so the parallel half of dimension $n-2$ avoids $D$. The Fano criterion decides exactly when a subspace **through zero** works.

## A finite certificate for failure

Choose a deletion-minimal $E\subseteq D$ on which two coordinates fail. Set $r=|E|-\dim\langle E\rangle$. A nonempty support of a linear functional on $E$ has at least four points. Indeed, two coordinates already separate the zero side of a proper cut. Adding a suitable multiple of the cut to the two-coordinate map preserves this side and avoids any three forbidden values on the other side. [Cut extension](fano/Green51ColourCutExtension.lean) · [Minimal restrictions](fano/Green51MinimalColourObstructions.lean)

Use the columns of a parity-check matrix for $E$, viewed as evaluations on its $r$-dimensional relation space. No one, two or three distinct columns sum to zero, since such a sum would give a nonempty functional support of size at most three. Thus the columns are distinct and nonzero. The set of columns is disjoint from its translate by any one column. It follows that
$$
2|E|\le 2^r\le 2^{|D|-\dim\langle D\rangle}.
$$
The bound on the size of a minimal certificate holds for every finite relation budget. [Parity checks](fano/Green51DirectionColumns.lean) · [Column packing](fano/Green51SmallColumnPacking.lean) · [Restriction and nullity](fano/Green51DirectionNullity.lean)

For the four-relation problem, three relations already suffice for a separator, so $r=4$ and $|E|\le8$. Equality would force every relation to have even size. To see this, test the packed columns with the coordinate of a nonconstant relation. A column on which the test vanishes translates the columns to their complement and preserves the test. A column on which the test equals one interchanges its two level sets in the whole relation dual. Exactly four of the eight original columns must therefore test positive. The constant tests also have even support. The assignment of one to every member of $E$ would extend to a linear functional, a contradiction. Now $|E|\le7$ and $\dim\langle E\rangle=|E|-4\le3$. Counting the nonzero vectors in the span forces equality in both bounds and gives the entire Fano plane. [Equality case](fano/Green51HalfColumnLayers.lean) · [Minimal size](fano/Green51CriticalColumnCount.lean) · [Fano recognition](fano/Green51CriticalFano.lean)

If a Fano plane is present, $A$ has at most one point in each coset of its span. This gives the upper bound $1/8$. Three coordinates suffice on every direction set with the stated budget. Choose a functional taking value one on a basis in $D$. At most four directions remain outside the basis, and the earlier two-coordinate theorem separates those remaining directions. A fibre of the resulting three-coordinate map attains at least $1/8$. In the Fano-free case a fibre of a two-coordinate map attains at least $1/4$. [Fano packing](fano/Green51FanoPacking.lean) · [Three-coordinate construction](fano/Green51FourRelationGap.lean)

## Sharpness for actual sumsets

For every $t\ge0$, there is a set of density exactly $1/8$ in binary dimension $6t+3$ for which the whole complement of $A+A$ consists of the seven nonzero vectors in a three-dimensional subspace. Take the graph of the dot product
$$
\mathbb F_8^t\times\mathbb F_8^t\longrightarrow\mathbb F_8,\qquad (x,y)\longmapsto\sum_i x_i y_i.
$$
At each nonzero shift of $(x,y)$ the difference of the two outputs runs through the entire field. At zero shift the only output difference is zero. This is the familiar bilinear construction of vectorial bent functions. The Lean proof finds a preimage for each prescribed output by solving one field equation. [Graph sumset](fano/Green51BilinearGraph.lean) · [Dimension, density and missing directions](fano/Green51FanoGraphExamples.lean) · [Carlet on vectorial Maiorana–McFarland constructions](https://www.math.univ-paris13.fr/~carlet/chap-vectorial-fcts-corr.pdf)

The minimum codimension of a linear subspace disjoint from a binary direction set is the critical number of the associated binary matroid. The Fano restriction is a classical obstruction to critical number at most two. The result here gives the converse under the four-relation budget and its precise implication for binary sumsets. Kohlmeyer and Kruer's general near-half-density theorem, formalized by Faldor, uses different hypotheses. [Nomoto and van der Pol on critical number and Fano restrictions](https://doi.org/10.1137/22M1511229) · [Upstream near-half result](https://github.com/google-deepmind/formal-conjectures/pull/8410)

## Replay

In the pinned Formal Conjectures Lake environment run

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51FanoGraphExamples
```
