# Four fifteen-point orbits in the binary eleven-cube

Let $A$ have fifteen points in $\mathbb F_2^{11}$, with no affine three-space in $A+A$. The number of fresh points that can be inserted while preserving avoidance is **1,024, 184, 81, or 72**. Each value occurs in exactly one affine orbit. In particular, every such set can grow to sixteen points. A second complete invariant is the number of eight-element subsets of $A$ with sum zero. [Four orbits and the extension bound](Green51FifteenAffineOrbits.lean) · [Eight-subset criterion](Green51FifteenPointPresentation.lean)

| Sixteen-point representative | Deleted coordinate mask | Extensions of the fifteen-point set |
| --- | ---: | ---: |
| First | 0 | 1,024 |
| First | 1016 | 184 |
| Second | 0 | 81 |
| Third | 0 | 72 |

The first, second, and third representatives have respectively 28, 32, and zero extensions before deletion. Thus even a deletion from the maximal sixteen-point orbit can have 72 ways to grow again. Each number in the table counts actual points of the eleven-cube. [Representative coordinates](ELEVEN-DIMENSIONAL-SIXTEEN-POINTS.md) · [Insertion certificates](Green51FifteenExtensionModels.lean)

Let $C$ be the augmented binary relation code on the fifteen labels. Its dimension is at least three and its minimum nonzero weight is at least eight. The first binary weight-transform identity restricts its nonzero weights to four distributions. In dimension four, all fifteen nonzero words have weight eight. In dimension three, either all seven have weight eight, six have weight eight and one has weight twelve, or five have weight eight and two have weight ten. Each distribution determines one code up to a permutation of the coordinates. A singleton of nonzero exceptional words and a pair of distinct nonzero words each have a single linear orbit. The binary weight-isometry theorem then gives the coordinate permutation and hence an affine map on the physical sets. [Weight distributions](Green51FifteenRelationSpectrum.lean) · [Weight-preserving maps](Green51SparseWordIsometries.lean)

This uses classical binary code theory. Bouyuklieva and Dzhumalieva-Stoeva tabulate effective-length binary codes of dimensions three and four in Tables A1 and A2. The earlier fifteen-point section in ambient dimension ten already gives affine uniqueness for the simplex case. Here the dimension-three cases and the physical insertion counts distinguish all four orbits in ambient dimension eleven. General Green 51 remains open. [Optimal Linear Codes and Their Hulls](https://www.mdpi.com/2227-7390/13/15/2491) · [Fifteen-point section](SIMPLEX-SECTION.md)
