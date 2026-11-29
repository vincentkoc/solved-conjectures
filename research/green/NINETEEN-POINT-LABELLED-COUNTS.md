# Labelled nineteen-point sets in the binary twelve-cube

For exactly **35,925,756,023,623,919,804,237,564,911,312,566,727,842,201,600** nineteen-point subsets $A$ of $\mathbb F_2^{12}$, the sumset $A+A$ contains no affine three-space. This count is $2941/2160$ times the order of the affine group. Among these sets, exactly **45/2941** are maximal under inclusion. The mean number of choices for a twentieth point preserving the avoidance property is **16300/2941**. [Labelled count and proportions](Green51NineteenMass.lean)

The frame rows below index the fifteen affine orbits. A column change is an invertible linear map on the six-dimensional relation coordinates that preserves the multiplicity of every column. Within each group of equal columns, the sites can also be permuted. Multiplying the two orders gives the full affine stabilizer of the nineteen-point set. [Column counting formula](Green51ColumnOrder.lean) · [Frame coordinates](Green51NineteenColumns.lean) · [Completion counts](NINETEEN-POINT-COMPLETIONS.md)

| Frame row | Column changes | Permutations within equal columns | Affine stabilizer order | Choices of a twentieth point |
| ---: | ---: | ---: | ---: | ---: |
| 5 | 2160 | 1 | 2160 | 64 |
| 7 | 120 | 4 | 480 | 64 |
| 8 | 8 | 2 | 16 | 6 |
| 9 | 16 | 2 | 32 | 12 |
| 10 | 120 | 2 | 240 | 6 |
| 11 | 720 | 2 | 1440 | 36 |
| 14 | 48 | 1 | 48 | 0 |
| 15 | 8 | 1 | 8 | 5 |
| 16 | 16 | 1 | 16 | 8 |
| 17 | 4 | 1 | 4 | 8 |
| 18 | 4 | 1 | 4 | 5 |
| 19 | 4 | 1 | 4 | 4 |
| 20 | 96 | 1 | 96 | 4 |
| 21 | 8 | 1 | 8 | 4 |
| 22 | 6 | 1 | 6 | 4 |

For each representative, the thirteen frame sites and six extra sites give a systematic basis for the affine relations. The six-bit columns record which basis relations contain each site. The orbit calculation fixes a sequence of independent vectors. At each step an invariant of binary addition bounds the possible images of the next vector, and explicit permutations attain each image. Once the fixed vectors span the relation coordinates, only the identity remains. [Relation basis](Green51NineteenRelations.lean) · [Stabilizer certificates](Green51ColumnCertificates.lean) · [Calculation for the maximal row](Green51NineteenOrder14.lean)

Orbit–stabilizer gives each labelled orbit size. Row 14 is the unique orbit with no completion. Every other set can be enlarged to twenty points, the maximum avoiding size in dimension twelve. Each twenty-point set contributes exactly twenty incident nineteen-point subsets, one for each point that can be deleted. This double count gives the stated mean. [Nineteen-point classification](Green51NineteenSpectrum.lean) · [Incidence count](Green51NineteenFlags.lean) · [Twenty-point labelled count](TWENTY-POINT-LABELLED-COUNTS.md)

The use of generator columns to study code equivalence is classical. Bouyuklieva and Bouyukliev give the underlying binary-code counts, and the twenty-point catalogue uses generator matrices published by Bouyuklieva and Dzhumalieva-Stoeva. The counts above concern the affine three-space condition on the double in dimension twelve. Green’s general guaranteed-dimension question remains open. [Fripertinger on generator matrices and group actions](https://imsc.uni-graz.at/fripertinger/papers/art16.pdf) · [Binary-code classification, Table 2](https://arxiv.org/html/2402.01255) · [Generator matrices](https://zenodo.org/records/15771416)
