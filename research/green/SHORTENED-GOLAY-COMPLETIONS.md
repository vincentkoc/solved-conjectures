# Which eleven-dimensional sets extend to the shortened Golay configuration?

A subset $A\subseteq\mathbb F_2^{11}$ is contained in an affine copy of the eighteen shortened Golay columns **if and only if** no subset of $A$ of size $4$, $6$, $10$, or $16$ sums to zero. The test holds at every cardinality. For a set of at least five points whose sumset $A+A$ avoids affine three-spaces, it suffices to test size ten. [Completion theorem](Green51ShortenedGolayCompletion.lean) · [The eighteen columns](Green51GolayWitnesses.lean)

Every size in the test is necessary. For each of the four sizes there is a set that fails to extend although every proper subset extends. Conversely, every inclusion-minimal failure has one of these four sizes. For example, take zero, the eleven binary coordinate vectors, and the four vectors with masks 63, 455, 729, and 1246. These sixteen points sum to zero. They have no four- or six-point zero sum, and a ten-point zero sum would give a six-point one by taking its complement. [Explicit obstructions](Green51ShortenedGolayObstructions.lean)

## Proof

At twelve or fewer points, a new point can be chosen outside the old set and all sums of 3, 5, 9, or 15 old points. Counting the forbidden choices gives strictly fewer than the 2,048 points of the ambient cube. Repeating the insertion reaches thirteen points while preserving the four tests. [Greedy extension](Green51SmallGreedy.lean)

At thirteen and fourteen points, the first binary weight-transform identity restricts the augmented relation code to five possible types at each length. The five representatives have distinct numbers of physical one-point extensions that still avoid an affine three-space. Representatives of types 1 through 3 sit inside extendable sixteen-point sets. Each of the last two contains an explicit ten-point zero sum. [Weight distributions](Green51SmallCodeProfiles.lean) · [Affine equivalence](Green51SmallOrbitTypes.lean) · [Representative coordinates and counts](Green51SmallOrbitModels.lean)

| Number of points | Type 1 | Type 2 | Type 3 | Type 4 | Type 5 |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 13 | 1,078 | 693 | 462 | 1,024 | 588 |
| 14 | 1,040 | 388 | 200 | 300 | 180 |

The known fifteen- and sixteen-point orbit classifications give the same choice between an extendable representative and a ten-point obstruction. Every seventeen-point avoider extends to eighteen. The eighteen-point avoiders form one affine orbit, and nineteen points force an affine three-space. Conversely, the eighteen columns have none of the four forbidden relations, a property inherited by all subsets. [Fifteen points](ELEVEN-DIMENSIONAL-FIFTEEN-POINTS.md) · [Sixteen points](ELEVEN-DIMENSIONAL-SIXTEEN-POINTS.md) · [Seventeen points](ELEVEN-DIMENSIONAL-SEVENTEEN-POINTS.md) · [Lifting to eighteen](Green51SmallCompletionLifts.lean)

The coding ingredients include the MacWilliams extension theorem and the classical binary Golay construction. Bouyuklieva and Dzhumalieva-Stoeva tabulate small binary linear codes by effective length and dimension. Östergård proved the unrestricted binary coding maximum $A(18,8)=64$. The present criterion concerns containment of prescribed points under an affine map of the eleven-cube. Green's general density question remains open. [Small-code classification](https://www.mdpi.com/2227-7390/13/15/2491) · [Östergård's paper](https://doi.org/10.1007/s10623-018-0532-z) · [Finite Green 51 thresholds](ELEVEN-DIMENSION-THRESHOLDS.md)
