# Higher coordinate bounds for binary sumsets

Fix \(k\ge2\) and \(c>0\). If \(2\pi c^2<(2k+1)/(k+1)\), then for every sufficiently large \(n\), each subset of \(\mathbb F_2^n\) of density at least \(1/2-c/\sqrt n\) has a linear subspace of dimension at least \(n-k\) in its sumset. In particular, three coordinates suffice throughout \(2\pi c^2<7/4\). Kohlmeyer and Kruer proved bounded codimension for every fixed \(c\). The bound here specifies a small codimension in the stated range. The companion two-coordinate theorem gives exact dimension on its own interval. [Dimension bound](higher-circuit-covers/Green51HigherDensityGuarantee.lean) · [Two-coordinate comparison](PAIR-COVER-BOUNDARY-RANK.md) · [Kohlmeyer and Kruer](https://liamkruer.com/assets/work/conjectures/problems/green-51/paper/proof.pdf)

Put \(K_k=k(4\cdot2^k+1)+k(k-2)\) and \(h_{2s}=1/2-\binom{2s}s/(2\cdot4^s)\). In finite dimension \(n\), density strictly above \(h_{2s}\) suffices when
\[
    (k+1)n+k+1+K_k < (2k+1)(2s+3).
\]
For example, \(n=4096,\ k=3,\ s=1177\) gives \(16490<16499\). The kernel of a linear map to \(\mathbb F_2^3\) then lies in the sumset. The proof uses the notebook's odd-circuit bound for missing directions and its central-binomial comparison. [Finite kernel theorem](higher-circuit-covers/Green51HigherKernelDimension.lean) · [Choice of Hamming layer](higher-circuit-covers/Green51FractionalGirthLayer.lean)

## Covering every \(k\)-set

Let \(S_i\subseteq C,\ A_i\subseteq Z\) be finite row families. Assume each \(k\)-element subset of \(C\) is contained in a row, and that every symmetric difference of rows satisfies
\[
  \left|\mathop{\triangle}_{i\in P}S_i\right|
  \le |P|+\left|\mathop{\triangle}_{i\in P} A_i\right|.
\]
Then every subfamily \(B\) satisfies
\[
    k|C|+\left|\bigcup_{i\in B}S_i\right|
      \le (k+1)|Z|+(k+1)|B|+K_k .
\]
For a shortest odd circuit \(C\) in a binary vector space, the absence of a linear map to \(\mathbb F_2^k\) that is nonzero on all the missing directions gives the covering hypothesis. Combine the \(k\) readouts belonging to the positions in a prescribed set \(P\). Their common zero must have a row containing all of \(P\). The basis complement supplies \(Z\), with \(|C|+|Z|\le n+1\). [Coordinate readouts](higher-circuit-covers/Green51ManyCircuitReadings.lean) · [Circuit inequality](higher-circuit-covers/Green51HigherCircuitGirth.lean)

Extend \(B\) to a maximal family whose union gains at least \(k+1\) positions per additional row. Each row now has at most \(k\) positions outside the union. Fix \(k-2\) such positions. Every remaining pair is covered by a row containing both vertices and all the fixed positions. On removing the fixed positions that row has exactly the chosen pair in the residual set. The complete-graph rank inequality, applied after averaging over the previously selected rows, pays for this residual set. [Seed extension](higher-circuit-covers/Green51SeededRowPacking.lean) · [Pair reduction](higher-circuit-covers/Green51AnchoredSetPairs.lean) · [Rank estimate](higher-circuit-covers/Green51HigherSupportRank.lean)

For pair covers the sharper additive constant is \(3\), also with an arbitrary starting family \(B\). In particular if \(D=3|Z|+3-2|C|\), one can delete at most \(4D\) positions from \(C\) so that every remaining row has size at most three. An independent enumeration checked 536,694 contracting row families on two through five positions and up to three label bits. Across all qualifying pair, triple and four-point covers it tested 175,720 choices of starting rows, including 10,900 pair-cover families for the deletion bound. [Pair-cover defect](higher-circuit-covers/Green51PairCoverDefect.lean)

Independent qualification checked 66 notebook source hashes and 69 kernel objects. There were 56 prior dependency-closed receipts and 13 fresh checks, including both pinned host modules and the literal comparison. The 10 new modules matched independently compiled objects byte for byte. All 18 new declarations and 253 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51HigherDensityGuarantee
~~~
