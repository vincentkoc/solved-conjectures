# Agreement sets of rectangular Steiner subline embeddings

Fix distinct points \(t,s\) of \(\mathbf P^1(K)\) over a finite field. An accepted injection into \(\mathbf P^1(L)\) carries each \(E\)-subline through \(t\) to an \(F\)-subline and each \(G\)-subline through \(s\) to an \(H\)-subline. The source subfields \(E,G\) are proper and have more than two elements. Assume one accepted injection \(u\) exists, and let \(N_j\) count all accepted injections agreeing with \(u\) at exactly \(j\) source points, including \(u\) itself. The two tested points and \(u\) can be chosen freely subject to these conditions. [Pencil tests](Erdos722EmbeddedPencilImages.lean) · [Agreement points](Erdos722FramedAgreementCounts.lean)

For each subfield \(U\subseteq K\), **every individual projective \(U\)-subline occurs as the exact agreement set of precisely \(\varphi([K:U])\) injections**. These are all agreement sets of size at least three. In particular, with \(q=|K|\) and \(j=|U|+1\),
\[
N_j\binom j3=\binom{q+1}3\varphi([K:U]).
\]
If \(j>2\) has no such subfield, then \(N_j=0\). The three common images of a frame reduce the remaining agreement question to the equalizer of two field embeddings. Counting embeddings extending each subfield restriction and inverting the divisor sums gives the totient multiplicity. Triple incidence in the canonical subline design then gives the displayed equality. [Exact agreement sets](Erdos722SpecifiedAgreementSublines.lean) · [Field multiplicity](Erdos722SubfieldIndexSpectrum.lean) · [Geometric count](Erdos722SublineDistanceDistribution.lean)

The small counts follow from ordered-tuple incidence. If \(V\) is the total number of accepted injections and \(Q=|L|\), then for \(0\le k\le3\),
\[
(Q+1)_k\sum_j(j)_kN_j=(q+1)_k V
\]
with falling factorials. Target projectivities act transitively on ordered tuples of up to three distinct points and preserve acceptance. The equations for \(k=0,1,2\) determine \(N_2,N_1,N_0\) after the large counts are known. [Uniform tuple fibers](Erdos722AgreementTupleFibers.lean) · [Moment identities](Erdos722AgreementMomentIdentities.lean) · [Small counts and excluded orders](Erdos722SmallAgreementCounts.lean)

## A seventeen-point source

Take binary fields \(|K|=16\), \(|L|=2^n\), \(4\mid n\). The theorem constructs subfields of order four giving the canonical \(S(3,5,17)\) and \(S(3,5,2^n+1)\), proves that accepted injections exist, and computes their entire agreement distribution about every accepted reference. Put \(x=2^n-16\). The number at Hamming distance \(17-j\) equals \(N_j\). [Binary family and 257-point specialization](Erdos722BinaryFiveBlockDistanceLaw.lean) · [Polynomial counts](Erdos722RectangularFiveBlockHistogram.lean)

| Agreements \(j\) | \(N_j\) for general target | \(N_j\) for the 257-point target |
|---:|---:|---:|
| 0 | \(4x^3+124x^2+1504x+6272\) | 62,805,632 |
| 1 | \(68x^2+1020x+5355\) | 4,166,955 |
| 2 | \(544x+3264\) | 133,824 |
| 3 | \(1360\) | 1,360 |
| 5 | \(68\) | 68 |
| 17 | \(1\) | 1 |
| All other \(j\) | \(0\) | 0 |

The last column sums to 67,107,840 labelled injections. The result concerns agreement between maps, so injections with the same image are counted separately. Witt's subline designs, the finite-field subfield lattice and the projective semilinear groups are classical. Bereg, Levy and Sudborough treat the minimum Hamming distance for projective semilinear permutation arrays. This theorem treats individual agreement sublines and full distributions between possibly unequal projective lines. Historical priority for the distribution is unestablished. The host asks for eventual existence for every admissible order and all \(1\le r<k\). This calculation uses its exact block-design predicate in the indicated field family. [Bereg, Levy and Sudborough](https://arxiv.org/abs/1511.04494) · [Pinned Erdős 722](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean)

## Replay

Run `Erdos722BinaryFiveBlockDistanceLaw` with the notebook’s `scripts/replay-research` in the pinned Formal Conjectures Lake environment. The independent exact-name kernel replay checked all 74 modules and 95 import edges. The 15 new modules matched the strict development objects byte for byte. All 51 new declarations, 15 prerequisites and 16 scope comparisons passed the audit. Two new declarations are axiom-free, and the others use only `propext`, `Classical.choice` and `Quot.sound`. The separately compared upstream existence statement retains its existing `sorryAx`.
