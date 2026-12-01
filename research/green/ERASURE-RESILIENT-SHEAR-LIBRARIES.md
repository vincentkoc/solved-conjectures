# Erasure tolerance of preselected cubic shears

Let \(K=\mathbb F_{2^m}\), with \(m\ge2\). After a finite list of graphs \(y=u_i x^3+b_i x^{2^e}+z_i\), let \(S\) be the labels of the remaining nonvertical displacements, where the label of \((h,y)\) is \((h^{2^{e+m}-3},y/h^3)\). A list \(B=(B_1,\ldots,B_t)\) of field elements supplies the binary span of candidate shears. After any \(d\) deletions, one may choose a coefficient from the surviving span. For every prescribed nonzero leading coefficient \(a\) and every \(T\subseteq S\), the final graph must leave exactly the labels in \(T\) uncovered. Its normalized shear is multiplied by \(a\), and the statement holds for every constant term.

The finite test for this property is exact. For each nonzero binary linear functional on the label coordinates, apply it to the trace evaluations of the \(t\) generators. Each resulting word must have more than \(d\) nonzero entries. Otherwise erasing its support leaves a functional that annihilates the surviving span. This equivalence allows the erased indices to depend on the entire list. [Graph equivalence](erasure-resilient-shear-libraries/Green51ErasedShearTraceCode.lean)

Suppose the first coordinates of the labels are linearly independent over \(\mathbb F_2\) and \(s=|S|>0\). For independent uniform \(B_j\), the trace evaluations form a uniform binary matrix. Set
\[
h=2^{-t}\sum_{j=0}^{d}\binom tj,\qquad M=(2^s-1)h.
\]
If \(P\) is the probability of surviving every allowed erasure, then \(1-M\le P\) and \(P(M+1-h)\le1-h\). Indeed \(M\) is the expected number of nonzero messages of weight at most \(d\). Distinct nonzero binary messages give independent evaluated words, so the variance of this count is \(M(1-h)\). [Matrix transfer](erasure-resilient-shear-libraries/Green51ShearErasureMatrixLaw.lean) · [Finite probability bounds](erasure-resilient-shear-libraries/Green51ShearDistanceProbability.lean)

For \(t\to\infty\), take \(s/t\to R\), \(d/t\to\delta\) and eventually \(0<d<t\), \(d\le t/2\). With \(H_2\) the binary entropy in bits, \(P\to1\) when \(R<1-H_2(\delta)\) and \(P\to0\) when \(R>1-H_2(\delta)\). Fields, initial graphs and the prescribed translations may vary along the sequence. The theorem concerns the conditional generator draw for independent label coordinates. The critical line and the unrestricted Green 51 problem remain open here. The binary random-code distance threshold is classical. The notebook proves its transfer to the cubic-graph corrections, including the quantifier over every erased subset. [Finite-field threshold](erasure-resilient-shear-libraries/Green51ShearErasureTransition.lean) · [Linial and Mosheiff on weight distributions of random binary linear codes](https://arxiv.org/abs/1806.08392)

Finite enumeration covered 195,242 matrices, checked 122 first- and second-moment pairs, and compared 26,188 deletion masks with the word-support criterion.

Independent qualification checked 801 notebook source hashes and 804 kernel objects. There were 783 prior dependency-closed receipts and 21 fresh checks, including both pinned host modules and the literal comparison. The 18 new modules matched independently compiled objects byte for byte. All 66 new declarations and 2814 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51ShearErasureTransition
~~~
