# Counting affine three-spaces in a binary sumset

Let \(A\) be a finite set in a finite vector space over \(\mathbb F_2\). Write \(N_j(A)\) for the number of sixteen-element subsets of \(A\) whose sum is zero and whose affine span has dimension \(j\). If \(A+A\) contains no three-dimensional linear subspace, the number of distinct affine three-spaces in \(A+A\) is exactly
\[
15N_{10}(A)+N_{11}(A).
\]
Each space is counted once by its eight points. The formula holds for every size of \(A\) and every finite ambient dimension. [Counting theorem](Green51RankMultiplicity.lean)

For \(|A|\ge5\), the existence test also covers sets whose double contains a linear three-space. An affine three-space occurs exactly when \(A\) has a four- or six-element zero sum, or a sixteen-element zero sum of affine rank at most eleven. Applied to every set of density at least \(\alpha\), with the five-label condition included, this gives a necessary and sufficient test for \(F(n,\alpha)\ge3\) for every \(n\) and \(\alpha\le1\) in Green 51. The growth of the full function remains open. [Rank and density tests](Green51AffineRankTest.lean) · [Pinned problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

The rank cutoff is sharp. In \(\mathbb F_2^{12}\), take zero, the twelve coordinate unit vectors, and the vectors with binary masks 127, 911, and 3087. These sixteen points sum to zero and have affine rank twelve. Their double avoids every affine three-space. [Checked example](Green51FullRankRelation.lean)

## How sixteen labels determine the count

A four- or six-element zero sum forces a linear three-space once there are five labels. Assume now that the double avoids linear three-spaces. Each represented affine three-space uses sixteen labels, and each of its eight points determines its unordered pair of labels uniquely. A second sixteen-element subset representing the same space must contain all the same pairs. Thus distinct supporting subsets contribute disjoint families of spaces. [Small zero sums](Green51SparseDimensions.lean) · [Pair uniqueness](Green51PairSupport.lean) · [Sixteen-label matching bound](Green51AffineMatchings.lean)

On sixteen labels of zero total, the augmented relation code contains the all-one word. If their affine rank is at most eleven, rank–nullity gives at least four dimensions of relations. The distance bound and the all-one word then give a paired partition that constructs an affine three-space. Conversely, any represented space localizes to labels of affine rank at most eleven. The two possible local configurations give the coefficients 15 and 1 in the counting formula. [Paired partition](Green51Hadamard.lean) · [Localization](Green51LocalFlats.lean) · [Two configurations](SIXTEEN-LABEL-TYPES.md) · [Their incidence counts](THREE-SPACE-COUNTS.md)

For an arithmetic check with both ranks present, take the 24 extended Golay labels in their listed order, first the units and then the extra columns. Append a binary coordinate equal to one on the first two labels and zero on the other 22. Independent enumeration gives 77 rank-ten and 330 rank-eleven zero sums, and counts \(15\cdot77+330=1485\) affine three-spaces directly in the double. The direct count takes each nonzero direction, forms pairs along that direction, and counts affine planes in the quotient. Each three-space has seven nonzero directions. [Golay labels](Green51GolayWitnesses.lean)

From the pinned Formal Conjectures checkout, set `notebook` to this repository's path and run `lake env python3 "$notebook/scripts/replay-research" Green51RankMultiplicity Green51FullRankRelation`.
