# Four parity coordinates on six vertices

Four coordinates mark arbitrary subsets of the edges of \(K_6\). A matching outputs one in a coordinate if it contains an odd number of that coordinate’s marked edges. Suppose every matching outputs at least as many ones as it contains edges. Choose one of the 15 perfect matchings uniformly. Keep all three edges with probability \(4/7\), or drop each of its three edges with probability \(1/7\). The maximum possible mean number of output ones is \(108/35\). Equivalently, the smallest total loss from the four individual upper bounds of \(6/7\) is \(12/35\). Four explicit assignments attain the minimum. [Minimum and attainment](sumset-exact-four-matching-loss/Green51SharpFourPrivateLoss.lean) · [Explicit assignments](sumset-exact-four-matching-loss/Green51FourMatchingWitnesses.lean)

## The equality cases

For one mark \(H\), let \(n_j(H)\) count perfect matchings meeting it in exactly \(j\) edges. Its score is \(C(H)=3n_0(H)+2n_2(H)+n_3(H)\), and its mean output is \(6/7-2C(H)/105\). The four scores sum to at least 18. At equality, their sorted list is one of
\[
(0,0,0,18),\quad (0,0,6,12),\quad (0,3,3,12),\quad (0,6,6,6).
\]
All four occur. The score-zero coordinates are full vertex stars. [Score formula](sumset-four-coordinate-matchings/Green51EncodedMatchingBias.lean) · [Profile classification](sumset-exact-four-matching-loss/Green51OptimalFourProfiles.lean)

Order the coordinates by score, breaking ties by the integer represented by their fifteen incidence bits. For a putative total of at most 18, the first three scores are at most four, six and nine respectively. The proof computes the score of every marking in parallel, using one bit position per marking. After fixing the first three marks, a further word records the eligible fourth marks. Each nonempty submatching of a perfect matching gives a parity test on the fourth coordinate. Intersecting these words with the score cutoff rules out every smaller total and every other equality profile. A separate exact finite extension check shows that every matching occurs inside one of the fifteen frames. [Score calculation](sumset-exact-four-matching-loss/Green51MatchingScoreBitplanes.lean) · [Fourth-coordinate checks](sumset-exact-four-matching-loss/Green51FourthCoordinateCompletions.lean) · [Matching extension](sumset-exact-four-matching-loss/Green51MatchingFrameExtensions.lean)

An independent calculation treated each required parity as an equation over \(\mathbb F_2\). Among 48,376 sorted triples passing the initial score bound, 7,340 had consistent fourth-coordinate equations. Solving the systems and checking the 17,320 completions gave 260 optimal coordinate sets after the ordering restriction, distributed 20, 120, 60 and 60 among the four displayed profiles. Permuting the six sites in each of the four displayed examples gives disjoint orbits of sizes 20, 120, 60 and 60. Together they account for all 260 computed optima. The orbit counts come from this independent enumeration. The Lean theorem classifies their score profiles.

## Stability across blocks

In an expanding family of \(B\) six-vertex blocks with \(e\) output coordinates, let \(U\) be the total loss on private coordinates and let \(E\) count blocks whose number of private coordinates differs from both zero and three. The four-coordinate minimum improves the mixed-matching inequality to
\[
30B+\left(\frac{21}{4}-\frac{35t}{12}\right)U+tE\le 9e
\qquad (0\le t\le 1/2).
\]
In particular \(E\le2(9e-30B)\). This gives quantitative stability for the six-point matching reduction used in the near-half Green 51 dimension bound. [Stability theorem](sumset-exact-four-matching-loss/Green51SharpPrivateStability.lean) · [Mixed matching bound](PRIVATE-MATCHING-MIXING.md)

Independent qualification checked 98 notebook source hashes and 101 kernel objects. There were 84 prior dependency-closed receipts and 17 fresh checks, including both pinned host modules and the literal comparison. The 14 new modules matched independently compiled objects byte for byte. All 29 new declarations and 387 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51SharpPrivateStability
~~~
