# Structure at the two-coordinate circuit bound

Let \(D\) be a set of forbidden directions in a binary vector space of dimension \(n\), with no odd zero-sum subset of size less than \(g\). If every linear map to \(\mathbb F_2^2\) vanishes somewhere on \(D\), the pair-cover bound gives \(5g\le3n+6\). When \(3n+6-5g\) is small, the circuit presentation has a prescribed shape. It contains disjoint triples of circuit positions. Almost every one of those rows has two basis coordinates that appear in no other selected row. The finite bounds below specify both exceptional counts. The canonical sumset statement applies the alternative to \(D=(A+A)^c\), using the density of \(A\) to bound its odd girth. [Forbidden-direction theorem](circuit-row-stability/Green51NearExtremalSumsets.lean) · [Shortest circuit and its basis](circuit-row-stability/Green51PackedCircuitBasis.lean) · [Pair-cover rank bound](PAIR-COVER-BOUNDARY-RANK.md)

Choose the shortest odd circuit \(C\) and the complementary basis labels \(Z\). Each \(u\in D\) is represented by sets \(S_u\subseteq C\) and \(A_u\subseteq Z\) of odd total cardinality whose vector sum is \(u\). Write \(m=\#C,\ z=\#Z,\ \Delta=3z+3-2m\), so that \(0\le\Delta\le3n+6-5g\). There are a deleted set \(K\subseteq C\), with \(\#K\le4\Delta\), and \(t\) selected rows with the following properties.

- Each selected \(S_u\setminus K\) has three positions. These triples are pairwise disjoint, and \(m-3t\le40\Delta+285\).
- The excess \(d=z-2t\) satisfies \(0\le d\le27\Delta+189\). At most \(4d\) labels of \(Z\) have incidence other than one among the selected rows.
- At most \(4d\) selected rows have fewer than two private labels. A private label belongs to exactly one selected row.

To extract the triples, first remove the exceptional set supplied by the seeded pair-cover bound. Each clipped row then has at most three positions. A maximal subfamily gaining three positions per row consists of disjoint triples. On the remaining positions the complete-graph rank bound at parameter three controls the number left uncovered. On every subset \(P\) of these rows, the clipped symmetric difference has size \(3\#P\). Contraction therefore forces the label symmetric difference to have size at least \(2\#P\). [Clipping and disjointness](circuit-row-stability/Green51ClippedCircuitRows.lean) · [Extraction bound](circuit-row-stability/Green51PackedRowRemainder.lean) · [Packing certificate](circuit-row-stability/Green51CircuitRowStability.lean)

## A sharp binary weight bound

In a binary linear encoding of \(t\) input bits by \(z\) output bits, suppose every input of weight \(b\) has output weight at least \(rb\). Then at most \(4(z-rt)\) output coordinates involve anything other than a single input. At most \(4(z-rt)\) input coordinates have fewer than \(r\) private outputs. The count includes identically zero outputs. [Finite estimates](circuit-row-stability/Green51ColumnIncidenceStability.lean)

Young and Polyanskiy used biased Bernoulli inputs to bound average weight in their converse for linear source-channel codes. Here each input bit is selected with probability \(3/4\). A parity of \(h\) inputs then has probability \((1-(-1/2)^h)/2\). This is \(3/4\) for \(h=1\) and at most \(9/16\) otherwise. Comparing the total output expectation with \(3rt/4\) gives the coefficient \(4\). Applying the pointwise weight assumption to the set of deficient input coordinates gives the second bound. [Young and Polyanskiy, Theorem 8](https://people.lids.mit.edu/yp/homepage/data/isit15_cjscc_convdual.pdf) · [Parity probabilities](circuit-row-stability/Green51PrivateColumnProbabilities.lean)

For sharpness use \(t=4m\) inputs, taking the parities of all \(t^3\) ordered triples, with repetitions. An input of weight \(b\) gives output weight \(b^3+3b(t-b)^2=b(12m^2+4(b-3m)^2)\). Thus \(r=12m^2\) is allowed, \(z-rt=16m^3\), and the number of nonprivate outputs divided by \(16m^3\) tends to four. Both \(r\) and \(t\) grow in this example. An independent enumeration checked 77,850 binary column multisets on up to four inputs and six outputs, including 1,749 with positive integral expansion. [Triple parity map](circuit-row-stability/Green51TripleParityMap.lean) · [Sharpness limit](circuit-row-stability/Green51TripleParityDefect.lean)

Independent qualification checked 75 notebook source hashes and 78 kernel objects. There were 58 prior dependency-closed receipts and 20 fresh checks, including both pinned host modules and the literal comparison. The 10 new modules matched independently compiled objects byte for byte. All 23 new declarations and 279 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51NearExtremalSumsets
~~~
