# Independent triples in shortest odd circuits

Let \(D=(A+A)^c\subseteq\mathbb F_2^n\). If \(h_{2s}<|A|/2^n\), put \(g=2s+3\) and \(\Delta=(3n+6-5g)_+\). Either \(A+A\) contains the kernel of a two-coordinate linear map, or there are a shortest odd circuit \(C\subseteq D\) and \(e\) disjoint six-point subsets of \(D\) satisfying
\[
  g\le |C|\le 3e+1105\Delta+7656 .
\]
Each six-point block consists of two triples. For **every** choice of one triple per block, a shortest odd circuit of \(D\) contains exactly the three prescribed points on every block. One point in each second triple serves as its marker. The family of shortest odd circuits shatters all \(e\) markers. Choosing the second triple on every block gives another shortest circuit meeting \(C\) in at most \(1105\Delta+7656\) positions. If \(g/n\to3/5\), then \(e\ge (1/5-o(1))n\) and the intersection is \(o(n)\). [Sumset theorem](shattered-circuit-blocks/Green51ShatteredSumsetDirections.lean) · [Trace and intersection consequences](shattered-circuit-blocks/Green51CircuitTraceConsequences.lean)

The count of shortest circuits already follows by taking the kernel of two binary syndromes. For the trace statement, choose a largest family \(B\) of rows having no nonempty subset with zero combined syndrome. Its size is at most the combined number of syndrome coordinates. For every \(i\) outside \(B\), some zero mask in \(B\cup\{i\}\) contains \(i\). Taking symmetric differences extends each prescribed subset of rows outside \(B\) to a zero mask while preserving every choice outside \(B\). These are the systematic coordinates of the binary kernel. [Preceding counting theorem](SHORTEST-CIRCUIT-COUNT.md) · [Syndrome coordinates](shattered-circuit-blocks/Green51FreeSyndromeCoordinates.lean) · [Pattern extension](shattered-circuit-blocks/Green51SystematicTradeMasks.lean)

The first triple in a block lies in \(C\). The second consists of the direction indexing the row and its two private basis labels. All six-point blocks are pairwise disjoint. Cancelling the exceptional coordinates makes the exchange exact in the original vector space. Each exchange preserves both the length and the zero vector sum. The same construction works for an arbitrary presentation of a binary obstruction, independently of the sumset criterion that supplies one here. An independent calculation tested all 2,867 free assignments across 1,211 small presentations, including 4,412 individual six-point traces. [Circuit witnesses](shattered-circuit-blocks/Green51CircuitSwitchWitnesses.lean) · [Finite defect bound](shattered-circuit-blocks/Green51IndependentCircuitTraces.lean)

Independent qualification checked 91 notebook source hashes and 94 kernel objects. There were 83 prior dependency-closed receipts and 11 fresh checks, including both pinned host modules and the literal comparison. The 8 new modules matched independently compiled objects byte for byte. All 13 new declarations and 308 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51ShatteredSumsetDirections
~~~
