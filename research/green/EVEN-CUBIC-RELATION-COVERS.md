# Random covers by cubic graphs in even degree

Let \(K=\mathbf F_{2^m}\) with \(m\) even. For each \(i\in I\), let \(G_i\) be the graph of \(x\mapsto u_i x^3+b_i x^{2^e}+z_i\), with \(u_i\ne0\). Write \(n=|I|\) and \(q=2^m\). A family covers if every \((h,y)\) with \(h\ne0\) belongs to at least one \(G_i+G_i\).

If \(2(n+3)+6\lfloor\sqrt m\rfloor\le m\), coverage is equivalent to the existence of an odd set \(S\subseteq I\) satisfying
\[
 \sum_{i\in S}u_i^{-1}=0,\qquad \sum_{i\in S}b_i/u_i=0 .
\]
The criterion also holds with \(n\) replaced in the dimension condition by the binary rank of the map \((s,t)\mapsto(\operatorname{Tr}((b_i s+t)/u_i))_i\). In even degree the word of all ones is the target for a common omission. Binary linear duality gives one relation of odd size precisely when this target lies outside the image. Projection onto the two inputs gives the two coefficient sums. The trace description of a quadratic APN derivative has classical antecedents. [Triplicate functions](https://doi.org/10.1007/s12095-022-00587-2) · [Rank and coverage](even-cubic-relation-covers/Green51EvenFrobeniusCoverCriterion.lean)

Sample the \(u_i\) uniformly from \(K^\times\) and the \(b_i\) uniformly from \(K\), independently across all coefficients. Fix the translations and choose any common \(e\ge0\). At \(n=3\) the only possible odd witness uses all three indices. The cover probability is exactly \((q-2)/(q(q-1)^2)\) whenever \(12+6\lfloor\sqrt m\rfloor\le m\). The first two reciprocal leading terms must be distinct. They determine the third, and the first two normalized shear coefficients determine their remaining sum. [Exact count](even-cubic-relation-covers/Green51EvenTripleCoverProbability.lean)

For \(n\ge3\), set \(L=2^{n-1}-n\), the number of odd subsets after removing the singletons, and \(A=q(q-1)\). Write \(P\) for the cover probability. The finite bounds are
\[
 L(A-q)-\binom L2 \ \le\ A^2P\ \le\ LA,\qquad
 \left|\frac{q^2P}{L}-1\right|\le\frac{3}{q-1}.
\]
Thus \(P\sim L/q^2\) throughout the dimension range above as \(q\to\infty\). The number of graphs, translations and common Frobenius exponent may all vary with the field. A prescribed subset equation determines one normalized coefficient pair. Completion fails only if its required leading entry vanishes. Two distinct subset equations determine two pairs, which gives the overlap bound in the two-term inclusion–exclusion estimate. [Finite union bounds](even-cubic-relation-covers/Green51OddWitnessUnionSize.lean) · [Limiting probability](even-cubic-relation-covers/Green51EvenFrobeniusRandomCovers.lean)

Direct graph addition in \(\mathbf F_{16}\) tests the dimension restriction. With zero translations there are \(13{,}824{,}000\) ordered coefficient triples. At \(e=2\) precisely \(53{,}760\) covered, all satisfying both equations. At \(e=3\) those same equations accounted for \(53{,}760\) covers, and \(184{,}320\) further triples covered. The coefficient criterion can therefore miss actual covers outside its range. A separate binary-span count checked the union estimates at 18 field-size and sample-size pairs. The unrestricted question in Green 51 remains open.

Independent qualification checked 221 notebook source hashes and 224 kernel objects. There were 201 prior dependency-closed receipts and 23 fresh checks, including both pinned host modules and the literal comparison. The 20 new modules matched independently compiled objects byte for byte. All 42 new declarations and 733 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51EvenFrobeniusRandomCovers
~~~
