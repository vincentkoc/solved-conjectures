# A pair-cover rank bound for binary sumsets

Let \(A\subseteq\mathbb F_2^n\) have density at least \(1/2-c/\sqrt n\). For each fixed \(c>0\) with \(1<2\pi c^2<5/3\), the largest affine dimension guaranteed in \(A+A\) is exactly \(n-2\) for all sufficiently large \(n\). In the lower bound the subspace can be taken linear. Kohlmeyer and Kruer proved bounded codimension for every fixed \(c\). The notebook's Hamming examples supply the upper bound on the guaranteed dimension here. [Dimension theorem](pair-cover-boundary-rank/Green51ShiftedSupportThreshold.lean) · [Hamming comparison](Green51DensityRankTransfer.lean) · [Kohlmeyer and Kruer](https://liamkruer.com/assets/work/conjectures/problems/green-51/paper/proof.pdf)

Write \(h_j=1/2-\binom{2k}{k}/(2\cdot4^k)\), where \(k=\lfloor j/2\rfloor\). The finite theorem gives dimension \(n-2\) whenever \(n\ge2\), \(3n+6<5(2s+3)\), and \(h_{2s}<\alpha\le h_n\). At \(n=4096,\ s=1228\), the strict integer comparison is \(12294<12295\). This covers every density in \((h_{2456},h_{4096}]\). [Finite theorem](pair-cover-boundary-rank/Green51ShiftedSupportThreshold.lean)

## Counting the circuit coordinates

For each index \(i\), take finite sets \(S_i\subseteq C\) and \(A_i\subseteq Z\). Suppose every two-element subset of \(C\) occurs together in some \(S_i\). For every index set \(P\), assume
\[
 \left|\mathop{\triangle}_{i\in P}S_i\right|
 \le |P|+\left|\mathop{\triangle}_{i\in P}A_i\right|.
\]
Then \(2|C|\le3|Z|+3\). Equality occurs for the three pairs of a triangle, each labelled by the same singleton. In the binary sumset problem, failure of a linear map into \(\mathbb F_2^2\) avoiding zero on the forbidden directions supplies just such a family. Its shortest odd circuit has length \(m=|C|\) with \(m+|Z|\le n+1\). Hence \(5m\le3n+6\). [Pair-cover bound](pair-cover-boundary-rank/Green51AveragedPairCoverRank.lean) · [Equality example](pair-cover-boundary-rank/Green51TriangleRowEquality.lean) · [Circuit reduction](pair-cover-boundary-rank/Green51ShiftedCircuitGirth.lean)

Choose a maximal family \(X\) of rows with \(|R|\ge3|X|\), where \(R=\bigcup_{i\in X}S_i\). Each remaining row meets \(W=C\setminus R\) in at most two positions. Set \(H=\bigcup_{i\in X} A_i\). Translate an arbitrary row word by the symmetric difference of a uniform subset of \(X\). Every coordinate in \(R\) and \(H\) is odd on exactly half the translates. On \(W\), the pair witnesses now label the edges of a complete graph using \(|Z\setminus H|\) bits. At zero label sum, the number of odd-degree vertices exceeds the edge count by at most \(a=\lfloor(|X|+|H|-|R|)/2\rfloor\). [Choice of rows](pair-cover-boundary-rank/Green51CoveredTripleRows.lean) · [Shifted support mean](pair-cover-boundary-rank/Green51ShiftedSupportMean.lean) · [Residual coordinates](pair-cover-boundary-rank/Green51ResidualCircuitCoordinates.lean)

## Binary labels on a complete graph

For \(w\) vertices, \(e\) label bits, and additive allowance \(a\) in the zero-label condition above, \(2w\le3e+4a+3\). Consider a path on four distinct vertices. A zero edge, or two disjoint edges with equal labels, spends one or two units of the allowance. Otherwise two incident edges have linearly independent labels. Remove the centre of that star and a basis of its leaves, and quotient out their labels. Any required correction on the removed star uses at most as many edges as it contributes odd vertices. This preserves the allowance on the remaining complete graph. Combining the finite inequality with \(|H|\ge|R|-|X|\ge2|X|\) gives the stated pair-cover bound. [Four-vertex step](pair-cover-boundary-rank/Green51FourVertexStarStep.lean) · [Finite rank inequality](pair-cover-boundary-rank/Green51SharpBoundarySlack.lean)

With \(a=0\), the minimum feasible label dimension divided by \(w\) tends to one. The upper example labels each edge by its two endpoint coordinates. For the lower bound, incident colours at a vertex of residual star rank \(d\) have at most \(2^d\) values. If every pair of disjoint edges has different colours, one representative edge of each colour meets every edge of that colour. Counting these incidences identifies a large star to contract. [Incidence bound](pair-cover-boundary-rank/Green51LocalEdgeColourIncidences.lean) · [Minimum dimension](pair-cover-boundary-rank/Green51MinimumBoundaryRank.lean)

An independent enumeration checked 4,257 labelled graphs, including 4,129 with positive minimum allowance. It also tested 37,792 shifted support means and 104,670 residual inequalities on finite row systems. The triangle attains the additive constant in both the proof and the enumeration.

Independent qualification checked 62 notebook source hashes and 65 kernel objects. There were 39 prior dependency-closed receipts and 26 fresh checks, including both pinned host modules and the literal comparison. The 23 new modules matched independently compiled objects byte for byte. All 52 new declarations and 251 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51ShiftedSupportThreshold
~~~
