# Sixteen-point zero sums up to affine equivalence

Let \(A\subseteq\mathbb F_2^n\) have sixteen elements with sum zero. Suppose \(A+A\) contains no three-dimensional linear subspace. Two such sets in the same ambient space are affinely equivalent exactly when their affine ranks agree. Every rank from 10 to \(\min(n,14)\) occurs. Thus there are five orbits for \(n\ge14\), and none for \(n<10\). [Orbit classification](Green51SixteenModels.lean)

The following representatives contain zero and the \(d\) coordinate unit vectors. The table specifies the remaining points by their binary masks, with bit \(i\) giving coordinate \(i\). The last column counts affine three-spaces as distinct sets of eight points in \(A+A\). [Checked representatives and counts](Green51SixteenModels.lean)

| Affine rank \(d\) | Additional masks | Affine three-spaces |
| ---: | --- | ---: |
| 10 | 685, 822, 967, 1016, 603 | 15 |
| 11 | 685, 1265, 1016, 603 | 1 |
| 12 | 3676, 1016, 603 | 0 |
| 13 | 1016, 7175 | 0 |
| 14 | 16383 | 0 |

The proof uses the relations among the augmented columns \((1,a)\), for \(a\in A\). Their binary relation code \(C\) has dimension \(15-d\) and contains the all-one word. Excluding linear three-spaces rules out nonzero relations of weight below eight. Adding the all-one word complements the support, so every word other than zero and one has weight eight. [Geometric criterion](Green51SparseDimensions.lean) · [Rank of augmented columns](Green51SixteenOrbits.lean)

Fix one coordinate and let \(U\subset C\) be the subcode vanishing there. Each nonzero word of \(U\) is balanced. Character orthogonality shows that every linear functional on \(U\) occurs equally often among the sixteen coordinate evaluations. The number \(2^{\dim U}\) therefore divides sixteen. Codes of equal dimension have the same evaluation multiplicities, and matching their coordinates identifies their augmented relations. The resulting affine map extends to the entire ambient space. This is the binary constant-weight argument underlying Bonisoli's classification of equidistant linear codes. [Lean proof of coordinate equivalence](Green51RepeatedAffineCodes.lean) · [Affine reconstruction](Green51AffineColumnRelations.lean) · [Bonisoli, 1984](https://iris.unimore.it/handle/11380/448444)

Each rank in the table is attained in its own dimension and persists under coordinate inclusion. The earlier incidence formula supplies the three-space counts, so ranks 12, 13 and 14 exhaust the configurations in this class whose doubles avoid every affine three-space. Green's question about the growth of the guaranteed dimension for general sets remains open. [Incidence formula](AFFINE-THREE-SPACE-RANKS.md) · [Pinned Green 51 statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)
