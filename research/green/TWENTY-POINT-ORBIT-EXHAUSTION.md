# Exhausting the twenty-point extremizers

Exactly nine affine orbits of twenty-point subsets of the binary twelve-cube have a double containing no affine three-space. The nine representatives and their distinguishing invariants are listed in the earlier classification. The new theorem proves exhaustion by a finite search in the cube itself. Its hypotheses are the ambient dimension and the cardinality of the set. Green’s general question about guaranteed coset dimension remains open. [Unconditional classification](Green51EffectiveTwenty.lean) · [The nine representatives](TWENTY-POINT-EXTREMIZERS.md) · [Pinned Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

The nineteen-point threshold in a hyperplane forces an extremizer to span the ambient affine space. An affine change of coordinates puts thirteen of its points at zero and the twelve coordinate unit vectors. Delete the remaining seven sites one at a time. Every predecessor still contains the frame and still avoids affine three-spaces in its double. Reversing the deletions reduces the problem to the following lists of one-point extensions. [Frame normalization](Green51FrameGrowth.lean) · [Extension induction](Green51FrameExtension.lean)

| New size | Predecessors | Marked extensions tested up to symmetry | Models in the next list |
| ---: | ---: | ---: | ---: |
| 14 | 1 | 4 | 4 |
| 15 | 4 | 13 | 7 |
| 16 | 7 | 24 | 10 |
| 17 | 10 | 44 | 14 |
| 18 | 14 | 92 | 25 |
| 19 | 25 | 111 | 23 |
| 20 | 23 | 83 | 22 |

For each predecessor the checker accounts for every twelve-bit label. A label already used cannot extend the set. A label equal to a sum of three or five distinct sites creates a four- or six-point zero sum, which gives a linear three-space in the double. For each remaining label, a sequence of verified affine automorphisms of the predecessor connects it to a marked extension. The images of the thirteen frame sites specify each map. The image of the full label set contains the target frame, which proves invertibility. The checker verifies that each marked extension maps onto a model in the next list. Checking the traversal only requires the displayed generators to be automorphisms. [Forbidden sums](Green51FrameObstructions.lean) · [Affine map certificates](Green51FrameMaps.lean) · [Traversal and verification](Green51FrameTraversal.lean) · [All seven levels](Green51FrameExhaustion.lean)

One of the 22 final models has nineteen sites in a hyperplane and therefore contains an affine three-space in its double. Explicit affine maps identify the other 21 models with the earlier code presentations. Their geometric tests give the nine survivors, and the octad pair counts prove uniqueness. Bouyuklieva and Bouyukliev gave the full-length even binary code classification used in the earlier proof. Here their representatives provide names for the final models. The finite extension proof supplies the geometric upper bound independently. [Final identifications](Green51FrameIdentification.lean) · [Octad tests](Green51TwentyCodeCases.lean) · [Table 2](https://arxiv.org/html/2402.01255) · [Generator data](https://zenodo.org/records/15771416)
