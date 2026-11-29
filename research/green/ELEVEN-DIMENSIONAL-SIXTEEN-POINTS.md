# Sixteen-point orbits in the binary eleven-cube

Let $A$ have sixteen points in $\mathbb F_2^{11}$, with no affine three-space in $A+A$. There are exactly three affine orbits. The number of points that can be added to $A$ while preserving this condition determines its orbit. Write $N_j(A)$ for the number of $j$-element subsets of $A$ whose sum is zero. [Classification and maximality](Green51SixteenAffineOrbits.lean) · [Affine invariance of the subset counts](Green51SixteenProfileEquivalence.lean)

| $N_{10}(A)$ | $N_{12}(A)$ | One-point extensions | Four extra coordinate masks |
| ---: | ---: | ---: | --- |
| 0 | 0 | 28 | 1016, 1510, 1749, 1867 |
| 0 | 2 | 32 | 1016, 247, 366, 1505 |
| 4 | 0 | 0 | 508, 755, 874, 2021 |

The representatives in the table contain zero, the eleven standard basis vectors, and the four listed points in binary coordinates. The third orbit is maximal under inclusion. Every set in either of the first two orbits extends to eighteen points, since every admissible seventeen-point set has twelve extensions. [Representatives](Green51SixteenAffineCases.lean) · [Maximal representative](Green51SixteenMaximalWitness.lean) · [Seventeen-point extensions](ELEVEN-DIMENSIONAL-SEVENTEEN-POINTS.md)

The augmented binary relation code has dimension four. Its nonzero words have weights eight, ten, or twelve. In the first orbit every nonzero word has weight eight. In the second there are two weight-twelve words. In the third the four weight-ten words sum to zero. The last condition follows by testing every dual half-space. These exceptional sets are each unique up to a linear change of basis in the code. Binary Fourier inversion recovers the multiplicities of the generator columns, so a weight-preserving isomorphism supplies a permutation of the sites. The affine code criterion then realizes that permutation by a change of coordinates in the eleven-cube. [Weight distributions](Green51SixteenRelationTypes.lean) · [Half-space test](Green51WeightTenHalfspaces.lean) · [Column isometries](Green51BinaryWeightIsometries.lean)

A fresh point is forbidden exactly when it is the sum of three, five, or fifteen distinct old points. Inserting it would create a zero-sum subset of size four, six, or sixteen. The finite certificates encode these subset sums as binary masks and test all 2,048 ambient points. Affine invariance carries each count from the representative to every set in its orbit. [Extension criterion](Green51ElevenExtensionSums.lean) · [Physical counts](Green51SixteenExtensionCertificates.lean) · [Invariance](Green51AffineExtensionCounts.lean)

The code classification has prior work. Bouyuklieva and Dzhumalieva-Stoeva list four binary $[16,4,8]$ classes of effective length sixteen and a unique $[15,4,8]$ class in Table A2. The all-weight-eight representative above adds a zero coordinate to the latter. The weight-isometry argument is the binary case of the MacWilliams extension theorem. The result here identifies which relations occur for the affine sumset condition and computes the allowable insertions in the ambient cube. Green 51 in general remains open. [Optimal Linear Codes and Their Hulls](https://www.mdpi.com/2227-7390/13/15/2491) · [MacWilliams’s 1962 dissertation](https://people-dev.math.fas.harvard.edu/dissertations/index.html)
