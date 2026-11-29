# How many eighteen-point completions contain a prescribed avoider?

Fix a set $A$ in the binary eleven-cube. A completion is an eighteen-point set $B$ containing $A$ such that $B+B$ contains no affine three-space. Each distinct set $B$ counts once. The eighteen-point avoiders form one affine orbit of shortened Golay columns. The earlier containment criterion decides whether a completion exists. Here the number of completions is determined for every avoider of size fifteen through eighteen. [Containment criterion](SHORTENED-GOLAY-COMPLETIONS.md) · [Completion counts](Green51FifteenCompletionNumbers.lean)

## Fifteen points

The number of one-point extensions identifies the affine orbit of a fifteen-point avoider. The middle three columns count how many of those extensions reach each sixteen-point orbit. The headings 28, 32 and 0 give the number of further one-point extensions available in that orbit. [Orbit representatives](ELEVEN-DIMENSIONAL-FIFTEEN-POINTS.md) · [Checked counts for the representatives](Green51FifteenChildTable.lean)

| One-point extensions of $A$ | Reach 28 | Reach 32 | Reach 0 | Eighteen-point completions of $A$ |
| ---: | ---: | ---: | ---: | ---: |
| 1,024 | 1,024 | 0 | 0 | 57,344 |
| 184 | 16 | 56 | 112 | 4,480 |
| 81 | 0 | 81 | 0 | 5,184 |
| 72 | 0 | 0 | 72 | 0 |

The orbit with 81 possible insertions has more completions than the one with 184. All 81 insertions reach the sixteen-point orbit with the most completions. In the last row every insertion reaches a maximal sixteen-point set.

## Counting completions

Every seventeen-point avoider lies in twelve eighteen-point sets. A sixteen-point avoider with $d$ possible insertions therefore lies in $6d$ completions. Marking one of the two missing points counts each completion twice. The three sixteen-point counts are 168, 192 and 0. An eighteen-point avoider has just itself as a completion. [Marked-point count](Green51CompletionIncidences.lean) · [Sixteen-point orbits](ELEVEN-DIMENSIONAL-SIXTEEN-POINTS.md)

From fifteen points a completed set has three possible marked insertions. If $a$ of the insertions reach the sixteen-point orbit of degree 28 and $b$ reach the orbit of degree 32, the number of completions is $(168a+192b)/3=56a+64b$. An insertion creates a new zero-sum subset precisely when the inserted point was the sum of the other members. Bit masks record the nine- and eleven-point sums needed to identify the resulting orbit. Affine invariance transfers the representative counts to any labelled set. [Insertion criterion](Green51InsertionRelationTypes.lean) · [Marked insertion masks](Green51MarkedInsertionMasks.lean)

These counts concern dimension eleven. Green's general density question remains open. [Finite thresholds and the original question](ELEVEN-DIMENSION-THRESHOLDS.md)
