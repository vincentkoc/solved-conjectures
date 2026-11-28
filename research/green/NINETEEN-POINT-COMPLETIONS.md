# Completing nineteen points in the binary twelve-cube

Exactly **fifteen affine orbits** of nineteen-point subsets $A$ of $\mathbb F_2^{12}$ have no affine three-space in $A+A$. For any such set, the number of choices of a twentieth point preserving this property belongs to $\{0,4,5,6,8,12,36,64\}$. Every count occurs. Two such sets are affinely equivalent exactly when they extend to the same set of twenty-point orbit types. [Classification and completion spectrum](Green51NineteenSpectrum.lean)

The middle column counts individual points in the ambient cube. The last column records each reachable orbit once, using the nine representatives of the twenty-point classification. For example, rows 5 and 7 both have 64 possible new points and share no twenty-point parent. [Exact completion coordinates](Green51CompletionModels.lean) · [Parent types](Green51CompletionProfiles.lean) · [Twenty-point classification](TWENTY-POINT-ORBIT-EXHAUSTION.md)

| Nineteen-point frame row | Choices of a twentieth point | Reachable twenty-point orbits |
| ---: | ---: | --- |
| 5 | 64 | 6, 14, 19 |
| 7 | 64 | 7, 10 |
| 8 | 6 | 6, 7, 19 |
| 9 | 12 | 6, 7 |
| 10 | 6 | 10, 14, 19 |
| 11 | 36 | 10, 19 |
| 14 | 0 | None |
| 15 | 5 | 7, 10, 11, 12 |
| 16 | 8 | 7, 12 |
| 17 | 8 | 7, 8, 9, 12 |
| 18 | 5 | 7, 9, 11 |
| 19 | 4 | 9, 12 |
| 20 | 4 | 11 |
| 21 | 4 | 9 |
| 22 | 4 | 8, 9 |

Row 14 is maximal under inclusion. Every strict superset has an affine three-space in its double. Among all avoiding nineteen-point sets, this orbit is characterized by having exactly thirty eight-point subsets with vector sum zero. A representative is obtained by removing site 6 from catalogue model 1. That twenty-point model already contains an affine three-space in its double. [Maximal representative](Green51SaturatedNineteen.lean) · [Eight-point subsets after deletion](Green51DeletionOctads.lean)

The proof puts each candidate in an affine frame. Eight of the 23 frame models already contain an explicit affine three-space in their doubles. For each remaining model, certified affine maps propagate one-point extensions from representative points to every possible new point. The terminal model determines whether that point completes the set and which twenty-point orbit it reaches. The fifteen resulting lists of parent types are pairwise distinct. [Affine frame exhaustion](Green51FrameExhaustion.lean) · [Eight exclusions](Green51CompletionFlats.lean) · [Extension certificates](Green51CompletionRows.lean)

Bouyuklieva and Bouyukliev classified full-length even binary codes, including the nineteen- and twenty-coordinate parameters underlying these frames. The twenty-point model names follow the generator matrices published by Bouyuklieva and Dzhumalieva-Stoeva. The finite result here classifies subsets by the affine three-spaces in their doubles and counts their admissible one-point extensions. Green’s general guaranteed-dimension question remains open. [Code classification, Table 2](https://arxiv.org/html/2402.01255) · [Generator matrices](https://zenodo.org/records/15771416) · [Pinned Green 51 problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)
