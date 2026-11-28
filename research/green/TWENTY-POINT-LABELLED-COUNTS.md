# Labelled twenty-point extremizers in the binary twelve-cube

Exactly **9,955,624,331,606,084,542,826,798,844,855,403,564,498,944,000** subsets $A$ of twenty points in $\mathbb F_2^{12}$ have no affine three-space in $A+A$. Choose twenty of the 4,096 points uniformly. The reciprocal probability of this event lies strictly between 69,635,115 and 69,635,116. Conditional on the event, the probability that exactly eight affine transformations preserve the set is **108/163**. [Labelled count and probability](Green51ExactTwentyCount.lean) · [Symmetry frequencies](Green51TwentySymmetryFrequency.lean)

The nine affine orbits were determined by the earlier extension search. Each row below gives the number of invertible affine maps preserving the indicated representative. The indices follow the existing catalogue. [Orbit exhaustion](TWENTY-POINT-ORBIT-EXHAUSTION.md) · [Representative coordinates](Green51TwentyCodeModels.lean)

| Representative | Affine symmetries |
| ---: | ---: |
| 6 | 96 |
| 7 | 8 |
| 8 | 48 |
| 9 | 8 |
| 10 | 120 |
| 11 | 48 |
| 12 | 16 |
| 14 | 4,320 |
| 19 | 240 |

An orbit with stabilizer of order $s$ contributes $|\mathrm{AGL}(12,2)|/s$ distinct subsets. Summing the reciprocals in the table gives $163/432$. The two rows with eight symmetries contribute $1/4$, giving their combined share $(1/4)/(163/432)=108/163$. The affine group has $2^{12}\prod_{i=0}^{11}(2^{12}-2^i)$ elements. [Orbit sizes](Green51FrameOrbitMass.lean) · [Group order](Green51FrameMass.lean)

The certificate fixes one site at a time. Every symmetry preserving the fixed sites also preserves incidence between the twenty sites and their 128 binary affine relations. Refining colours along this incidence relation restricts the possible images of the next site. For each possible image the certificate supplies an affine map attaining it. Once all twenty colours are distinct, only the identity remains. Across the nine representatives, 46 refinement rounds and 144 explicit maps certify 28 successive orbit sizes. This proves both bounds on each stabilizer order. [Incidence check](Green51StabilizerColors.lean) · [Affine witnesses](Green51StabilizerWitnesses.lean) · [Stabilizer chain](Green51StabilizerOrders.lean)

Bouyuklieva and Bouyukliev classified the full-length even binary codes providing the representative names. Bouyuklieva and Dzhumalieva-Stoeva published generator matrices. Leon developed partition methods for code automorphism groups. The present count concerns twenty-point subsets of the binary twelve-cube. Green’s general guaranteed-dimension question remains open. [Code classification, Table 2](https://arxiv.org/html/2402.01255) · [Generator matrices](https://zenodo.org/records/15771416) · [Leon](https://doi.org/10.1109/TIT.1982.1056498) · [Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)
