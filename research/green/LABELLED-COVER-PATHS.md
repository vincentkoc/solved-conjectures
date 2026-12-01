# Joint omission histories of sparse cubic graph covers

Let \(K=\mathbb F_{2^m}\), \(q=2^m\), \(j=2^{e+m}-3\), and \(H=\{h^j:h\in K^\times\}\). For each of the first \(n\) graphs of \(u_i x^3+b_i x^{2^e}+z_i\), sample \(u_i\) uniformly in \(K^\times\) and \(b_i\) uniformly in \(K\), independently across rows. After seeing these rows, prescribe any list of \(L\) further nonzero leading coefficients. Sample their \(L\) shear coefficients independently and uniformly in \(K\). The translations of the graphs may be chosen after their coefficients are known.

At each time \(n+t\), \(0\le t\le L\), record all nonvertical points missed by the union of the graph self-sumsets. The following experiment approximates the joint law of those \(L+1\) sets.

1. Independently retain each label in \(H\times K\) with probability \(2^{-n}\).
2. At each subsequent row, toss an independent fair coin for every surviving label. Retain a label until its first loss.
3. At every recorded time, include \((h,y)\), \(h\ne0\), exactly when the label \((h^j,y/h^3)\) survives.

If \(m\to\infty\), \(|H|/q\to0\), and \(q|H|2^{-n}\to\lambda\in(0,\infty)\), the error tends to zero uniformly over all finite horizons \(L\), all such choices of leading coefficients and translations, and all events of the whole history. Points with the same label are always lost together. [Uniform theorem](labelled-cover-paths/Green51UniformLabelledCoverPaths.lean) · [Exact graph comparison](labelled-cover-paths/Green51PhysicalCubicPrefixHistories.lean)

The crucial condition for a prescribed leading coefficient is binary linear independence of the first coordinates of the surviving labels. In the sparse critical window this holds with probability tending to one. On that event, the trace map from a single uniform shear onto the bit vectors of the surviving labels has constant fibres. Prescribed coefficients change the normalization of the shear and translate the vector. Conditional on the initial rows, its complete future bit array is therefore exactly uniform for every horizon. The quantitative error bound is the probability of horizontal dependence plus the initial labelled total variation. [Rank estimate](labelled-cover-paths/Green51CriticalProjectedIndependence.lean) · [Conditional law](labelled-cover-paths/Green51ConditionalCoverHistories.lean) · [Initial labelled law](LABELLED-ORBIT-OMISSIONS.md)

Independent marking and thinning are classical constructions. Mikhailov studies counts of restricted solutions of random finite-field linear equations. The comparison here keeps the actual physical omission sets and a shared shear within each future graph. [Last and Penrose, chapter 5](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf) · [Mikhailov](https://doi.org/10.4213/dm4)

Direct finite-field checks compared 182,640 physical point tests with graph self-sumsets in \(\mathbb F_4,\mathbb F_8,\mathbb F_{16}\). On horizontally independent lists, 157,329 two-row distributions gave the exact fair-word counts for every tested pair of leading coefficients. In 75 controls where two labels shared their first coordinate, only two of the four one-row words occurred. The unrestricted Green 51 problem remains open.

Independent qualification checked 394 notebook source hashes and 397 kernel objects. There were 380 prior dependency-closed receipts and 17 fresh checks, including both pinned host modules and the literal comparison. The 14 new modules matched independently compiled objects byte for byte. All 54 new declarations and 1419 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51UniformLabelledCoverPaths
~~~
