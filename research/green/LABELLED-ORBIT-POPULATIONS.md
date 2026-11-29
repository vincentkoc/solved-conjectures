# How frequent are the fifteen- and sixteen-point avoiders?

Among all sixteen-point subsets $A$ of $\mathbb F_2^{11}$ for which $A+A$ avoids every affine three-space, **exactly $420/541$ are maximal**. The remaining $121/541$ extend to eighteen points. At fifteen points every avoider has a one-point extension, but only $43867/164827$ extend to eighteen. These fractions give each labelled subset of the cube equal weight. [Completion fractions](Green51OrbitCompletionFractions.lean) · [Maximal sixteen-point sets](Green51SixteenAffineOrbits.lean)

## Labelled counts and stabilizers

There are exactly $465184134552312520859831424799211520$ fifteen-point avoiders. Multiply each weight below by $2822256878741422951699851509760$ to obtain the number in that orbit. The stabilizer consists of all affine motions of the eleven-cube that preserve a fixed member. [Population counts](Green51OrbitPopulations.lean) · [Affine stabilizers](Green51OrbitStabilizerOrders.lean)

| Possible insertions | Orbit weight out of 164,827 | Stabilizer order |
| ---: | ---: | ---: |
| 1,024 | 27 | 20,643,840 |
| 184 | 25,920 | 21,504 |
| 81 | 17,920 | 31,104 |
| 72 | 120,960 | 4,608 |

There are exactly $2638381198577661763550702784196116480$ sixteen-point avoiders. The common multiplier for this table is $4876859886465178860537343408865280$. The orbit with zero insertions accounts for more than three quarters of the level.

| Possible insertions | Orbit weight out of 541 | Stabilizer order |
| ---: | ---: | ---: |
| 28 | 16 | 20,160 |
| 32 | 105 | 3,072 |
| 0 | 420 | 768 |

## Counting by deletion

Delete one of the sixteen points. The four columns give the insertion degree of the resulting fifteen-point set. An independent count of each deleted representative's available binary labels gives the entries. Affine motions preserve these counts. [Deletion certificates](Green51DeletionExtensionTable.lean) · [Transfer to physical subsets](Green51DeletionExtensionCounts.lean)

| Degree before deletion | Reach 1,024 | Reach 184 | Reach 81 | Reach 72 |
| ---: | ---: | ---: | ---: | ---: |
| 28 | 1 | 15 | 0 | 0 |
| 32 | 0 | 8 | 8 | 0 |
| 0 | 0 | 4 | 0 | 12 |

Deleting a point of a seventeen-point avoider gives two sets of degree 28 and fifteen of degree 32. This determines the populations of those two orbits from the known seventeen-point count. For example, each degree-28 set has 28 insertions, while each seventeen-point set has two deletions of that type. Between sizes fifteen and sixteen the deletion table above and the earlier insertion table count the same incident pairs. The resulting equations also determine the size of the saturated orbit. Dividing the affine group order by each labelled population gives the stabilizer orders. [Marked incidence identity](Green51MarkedIncidenceBalance.lean) · [Orbit equations](Green51LabelledOrbitRelations.lean) · [Insertion table](GOLAY-COMPLETION-COUNTS.md) · [Seventeen-point count](Green51SeventeenIncidences.lean)

The underlying orbit classification uses classical binary code theory, including the small-code classifications discussed in the fifteen- and sixteen-point notes. These are finite labelled counts in dimension eleven. Green's general density question remains open. [Fifteen-point classification and references](ELEVEN-DIMENSIONAL-FIFTEEN-POINTS.md) · [Sixteen-point classification and references](ELEVEN-DIMENSIONAL-SIXTEEN-POINTS.md)
