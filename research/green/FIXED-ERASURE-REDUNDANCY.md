# Optimal overhead for erasures of cubic shears

Fix the initial cubic graphs over \(K=\mathbb F_{2^m}\). Let \(S\) be the labels of the remaining nonvertical displacements, with \(s=|S|>0\) and with linearly independent first coordinates. Write \(L_d(s)\) for the shortest list of normalized shears that works after any \(d\) positions are erased. For each desired set of surviving labels and each prescribed nonzero leading coefficient, the correction may choose from the span of the remaining generators. The requirement holds for every constant term. The same minimum is attained for every such field and sample.

For each fixed integer \(r\ge0\), for all sufficiently large \(s\),
\[
 r\log_2s-\log_2(r!)\le L_{2r}(s)-s\le r\log_2s+2r.
\]
For every \(s>0\) and \(r\ge0\), \(L_{2r+1}(s)=L_{2r}(s)+1\). An extra generator equal to the sum of the old generators appends a parity bit to every trace word. Puncturing proves the reverse inequality. [Original graph statement](fixed-erasure-redundancy/Green51LeastRobustShearLibrary.lean) · [Parity extension](fixed-erasure-redundancy/Green51ParityExtendedShears.lean)

There are finite bounds before taking limits. At length \(n\), every feasible list for \(2r\) erasures satisfies
\[
 \sum_{j=0}^{r}\binom nj\le 2^{n-s},\qquad s^r\le r!\,2^{n-s}.
\]
For sufficient conditions, choose an integer \(k\ge1\). A list exists if \(n+1\le2^k\) and \(s+rk\le n\). Its parity-check columns are taken from \((x,x^3,\ldots,x^{2r-1})\) at distinct nonzero field elements. The signed Green 50 notebook proves the required absence of short zero sums. The current result shortens the columns to the requested list size, lifts the resulting code into the original field-shear model, and proves matching logarithmic order for its minimum. [Sphere packing](fixed-erasure-redundancy/Green51ErasureHammingPacking.lean) · [Finite construction](fixed-erasure-redundancy/Green51ShortenedBCHShears.lean) · [Earlier column proof](Green50BCH.lean) · [Bose and Ray-Chaudhuri (1960)](https://www.sciencedirect.com/science/article/pii/S0019995860902874) · [Hamming (1950)](https://doi.org/10.1002/j.1538-7305.1950.tb00463.x)

Independent finite calculations checked 104,058 ordinary syndromes and 110,300 parity-extended syndromes across 78 shortened lengths and error radii over fields of order two through 64. The unrestricted Green 51 problem remains open.

Independent qualification checked 818 notebook source hashes and 821 kernel objects. There were 811 prior dependency-closed receipts and 10 fresh checks, including both pinned host modules and the literal comparison. The 7 new modules matched independently compiled objects byte for byte. All 27 new declarations and 2879 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51LeastRobustShearLibrary
~~~
