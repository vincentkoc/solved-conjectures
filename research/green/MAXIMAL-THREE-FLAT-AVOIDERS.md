# Maximal three-flat avoiders in the binary eleven-cube

A set $A\subseteq\mathbb F_2^{11}$ avoids three-flats if its sumset $A+A$ contains no translate of a three-dimensional subspace. It is maximal if every proper superset loses this property. There are exactly three affine orbits of maximal avoiders. Their sizes are 4, 16 and 18, so cardinality alone decides whether two maximal avoiders are affinely equivalent. [Orbit classification](Green51MaximalAvoiderOrbits.lean)

| Points | Description | Labelled subsets |
| ---: | --- | ---: |
| 4 | An affine plane | 357,389,824 |
| 16 | The sixteen-point orbit with no admissible insertion | 2,048,281,152,315,375,121,425,684,231,723,417,600 |
| 18 | An affine image of the shortened Golay configuration | 728,277,743,045,466,709,840,243,282,390,548,480 |

Together these account for **2,776,558,895,360,841,831,265,927,514,471,355,904** labelled subsets. The two larger counts come from the labelled orbit calculation and the eighteen-point extremizer classification. [Total count](Green51MaximalAvoiderCount.lean) · [Sixteen-point orbit populations](LABELLED-ORBIT-POPULATIONS.md) · [Eighteen-point count](Green51ElevenExtremalMass.lean)

## Why four points suffice

For a four-point affine plane, translating by one of its points gives a two-dimensional subspace. Adding any point outside the plane makes the sumset contain that subspace and its other coset in a three-dimensional space. Conversely, any four points of nonzero sum, and every smaller set, extend to a shortened Golay configuration. Each triple of distinct points determines its fourth point by addition, and each plane has four triples. Thus the number of planes is $\binom{2048}{3}/4$. [Small maximal sets](Green51SmallMaximalAvoiders.lean) · [Plane count](Green51ZeroSumPlaneCount.lean) · [Plane orbit](Green51ZeroSumPlaneOrbit.lean)

## Why the intermediate sizes drop out

For an avoider of size $n\ge5$, a failed insertion in the eleven-cube is either an existing point or the sum of three, five or fifteen distinct old points. Counting these possibilities leaves at least $2048-n-\binom n3-\binom n5-\binom n{15}$ admissible points. Every avoider of size 5 through 13 therefore has at least 462 insertions. The known fourteen- and fifteen-point orbit tables give at least 72 insertions throughout sizes 5 through 15. Both bounds are attained, at sizes 13 and 15 respectively. [Extension bound](Green51SmallExtensionLowerBound.lean) · [Small orbit table](Green51SmallOrbitModels.lean) · [Fifteen-point table](Green51FifteenAffineOrbits.lean)

At size sixteen only the degree-zero orbit is maximal. Every seventeen-point avoider has twelve insertions. Eighteen points is the maximum size in this cube. The finite classification uses the earlier coding-theoretic results on these sizes and leaves Green’s general density problem open. [Size classification](Green51MaximalAvoiderSizes.lean) · [Completion counts](GOLAY-COMPLETION-COUNTS.md)
