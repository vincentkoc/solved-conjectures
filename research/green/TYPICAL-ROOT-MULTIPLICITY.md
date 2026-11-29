# Many root sizes at almost every row cardinality

Fix a positive integer \(t\). Apart from a set of positive integers \(k\) of upper Buck density zero, there are \(B\subseteq\mathbb F_2^n\) and \(u\ne0\) such that
\[
 |B|=k,\qquad B+B=\mathbb F_2^n\setminus\{u\},\qquad 2^n\le16tk.
\]
Form \(T\) by adding \(\{(0,0)\}\cup(\{1\}\times B)\) to itself. At least \(t\) distinct integers occur as \(|A|\) with \(A+A=T\). The largest affine subspace contained in \(T\) has dimension \(n-1\). In particular, the ambient row density is at least \(1/(16t)\). [Theorems on the literal finite sets](typical-root-multiplicity/Green51TypicalRootMultiplicity.lean)

The exceptional-set assertion is uniform in the location of the size window. For each \(\varepsilon>0\) there is one positive period \(P\) and a set of at most \(\varepsilon P\) residues containing every exceptional \(k\bmod P\). The set under study consists of integer cardinalities. Among the many rows of a particular cardinality, the construction only needs one. [Periodic covers](Green33PeriodicCovers.lean) · [Two-orbit counting asymptotic](EXCEPTIONAL-ROW-SIZES.md)

## Multiplying all splittings of one row

Write \(C,D\) for subsets containing zero with \(C+D=B\) and \((C+C)\cup(D+D)=B+B\). A split gives a root of size \(|C|+|D|\), and \(|C||D|=k\). For a sufficiently large prescribed multiplier \(m\), take a partial binary graph on exactly \(m\) inputs whose differences cover every output in each nonzero input direction. Lifting \(D\) gives fibre sizes \((|C|,m|D|)\). Lifting \(C\) gives \((m|C|,|D|)\). Every old split produces both choices for the same new row of size \(km\). [Partial layers](typical-root-multiplicity/Green51PartialRootLayers.lean) · [Both choices](typical-root-multiplicity/Green51ArbitraryMultiplierStep.lean)

The reciprocal construction fits the partial graph in the first suitable dyadic capacity, below \(2m\). Thus a doubling of the number of candidate first-fibre sizes costs at most a factor of two in inverse row density. Taking \(m>k\) separates old fibre sizes from their multiples. Given a fixed product, two pairs give the same sum only if they agree up to interchange. These observations turn the candidate sizes into distinct root cardinalities. [Chart capacities](typical-root-multiplicity/Green51DyadicSupportDensity.lean) · [Fibre counts](typical-root-multiplicity/Green51FiniteFactorMenus.lean) · [Density bound](typical-root-multiplicity/Green51MultiplicativeMenus.lean) · [Reciprocal charts](RECIPROCAL-DERIVATIVES.md)

To pass to exact integer sizes, start with the one-hole examples at every \(k\ge10\). At each stage, finitely many primes above all current thresholds suffice to make the integers avoiding them lie in residue classes of arbitrarily small total density. The product of an old divisor and a fresh prime divides any multiple of both. A final arbitrary multiplier realizes the specified integer size. [Finite prime covers](typical-root-multiplicity/Green51FiniteDivisorCovers.lean) · [Divisor iteration](typical-root-multiplicity/Green51DivisorAnchorIteration.lean) · [Prime supply](Green33PrimeDensitySieve.lean)

For example, a 1,028-point row in a cube of order 4,096 gives a single sumset with roots of sizes 261 and 1,029. Direct integer convolution verifies both squares. The earlier dimension-wise construction gives linearly many root sizes for selected half-size rows. [Dimension-wise result](ROOT-SIZE-MULTIPLICITY.md)

Run `lake env python3 "$NOTEBOOK/scripts/replay-research" Green51TypicalRootMultiplicity` in the pinned Formal Conjectures Lake environment.
