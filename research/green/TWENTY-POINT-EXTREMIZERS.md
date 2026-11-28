# Twenty-point extremizers in twelve binary dimensions

There are nine explicitly constructed, pairwise affinely inequivalent twenty-point subsets of \(\mathbb F_2^{12}\) whose doubles contain no affine three-space. Twenty is the largest possible size. Assuming the published count of full-length even binary \([20,7,8]\) codes, every extremizer belongs to exactly one of these nine orbits. The Lean declaration `nine` is unconditional. The separate declaration `classification` takes the coding-theory count as its sole premise. [Orbit theorems](Green51TwentyOrbitClassification.lean) · [Twenty-one-point threshold](Green51TwentyOneBounds.lean)

Each representative contains zero and the twelve coordinate unit vectors. The seven additional points are written as binary masks, with bit \(i\) in coordinate \(i\). The last column is the sum of squared octad counts over ordered pairs of distinct sites. [Point sets](Green51TwentyCodeModels.lean) · [Incidence totals](Green51TwentyCodeOrbits.lean)

| Code index | Seven additional masks | Pair-incidence sum |
| ---: | --- | ---: |
| 6 | 3425, 2829, 1625, 2358, 3798, 3626, 3637 | 27896 |
| 7 | 1141, 2829, 441, 3798, 2358, 2506, 2517 | 21392 |
| 8 | 3199, 869, 3801, 2358, 4064, 2506, 2517 | 18656 |
| 9 | 1965, 1438, 2769, 2390, 4064, 2474, 2485 | 18600 |
| 10 | 3185, 437, 2447, 2857, 3366, 3802, 3749 | 23896 |
| 11 | 3125, 3556, 2447, 2781, 3282, 3886, 3921 | 20216 |
| 12 | 2021, 1363, 3453, 1930, 2484, 3660, 4019 | 19448 |
| 14 | 1270, 843, 1443, 1496, 2502, 1594, 1989 | 33840 |
| 19 | 1622, 3775, 2294, 3781, 731, 3367, 3288 | 28776 |

For a labelled configuration \(A\), take the binary relations among the twenty columns \((1,a)\). Removing any one label of an extremizer leaves nineteen labels. They span the whole affine twelve-space because nineteen labels in an affine hyperplane already force a three-space in the double. Thus the relation code has dimension seven and every coordinate occurs. Every relation has even weight. A relation of weight four or six gives a linear three-space, and the binary Plotkin bound guarantees a word of weight eight. Two configurations are affinely equivalent exactly when a coordinate permutation identifies their relation codes. [Extremizer code parameters](Green51TwentyExtremizers.lean) · [Affine equivalence](Green51AffineCodeOrbits.lean)

For each of the 21 displayed presentations, the seven systematic generators enumerate all 128 relations. A weight-sixteen word witnesses an affine three-space exactly when its support contains at least sixteen codewords, counting zero. This test leaves nine presentations. The 21 pair-incidence sums are all distinct. Since permuting sites preserves that sum, every two presentations represent different affine orbits. [Shortening criterion](Green51ShortenedRelations.lean) · [Survivors](Green51TwentyCodeCases.lean) · [Pair-incidence invariant](Green51CodePairEnergy.lean)

Bouyuklieva and Bouyukliev give 21 equivalence classes of even full-length \([20,7,8]\) codes in Table 2. The catalogue used here was recovered by extending the generator matrices for the authors' 1,418 full-length even \([20,6,8]\) codes. The Lean proof verifies the resulting 21 codes, their pairwise inequivalence and the geometric test. Exhaustion uses only the numerical upper bound, expressed by saying that every list of 22 eligible codes has an equivalent pair. Green's general question about the dimension guaranteed at a given density remains open. [Table 2](https://arxiv.org/html/2402.01255) · [Generator data](https://zenodo.org/records/15771416) · [Exact external premise](Green51FiniteCodeCap.lean) · [Pinned Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)
