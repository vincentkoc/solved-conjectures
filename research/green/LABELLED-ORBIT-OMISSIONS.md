# The full omission pattern for sparse cubic graph covers

Let \(K=\mathbb F_{2^m}\), \(q=2^m\), and \(m\ge2\). For every row \(i\le n\), choose \(u_i\) uniformly from \(K^\times\) and \(b_i\) uniformly from \(K\), independently. Prescribe \(z_i\in K\) and let \(\Gamma_i\) be the graph of \(u_ix^3+b_ix^{2^e}+z_i\). Write \(U\) for the set of all points in \(K^\times\times K\) missed by every \(\Gamma_i+\Gamma_i\).

Put \(j=2^{e+m}-3\), \(H=\{h^j:h\in K^\times\}\) and \(M=q|H|\). Generate a reference set \(V\) by retaining each label of \(H\times K\) independently with probability \(2^{-n}\). Include \((h,y)\) in \(V\) precisely when the label \((h^j,y/h^3)\) was retained. Along every sequence with \(m\to\infty\), \(|H|/q\to0\) and \(M2^{-n}\to\lambda\in(0,\infty)\),
\[
 \max_{\mathcal A}\big|\Pr(U\in\mathcal A)-\Pr(V\in\mathcal A)\big|\longrightarrow0 .
\]
The maximum ranges over all families of nonvertical point sets and allows a different family at every field. In particular it covers spatial tests, including ones depending on field coordinates. All points carrying the same label have the same omission status. The independent trials in the reference experiment belong to the \(M\) labels. [Physical graph theorem](labelled-orbit-omissions/Green51GraphOmissionVariation.lean) · [Exact point-to-label formula](labelled-orbit-omissions/Green51PhysicalOmissionLabels.lean)

For a uniform binary trace sample, any linearly independent tuple of \(r\) distinct labels has joint survival probability \(2^{-nr}\). On a tuple of rank \(d<r\), the absolute error is at most \(2^{-nd}\). The translated-pair bound from the sparse power-image argument makes the sum of these errors over all tuples of each fixed size tend to zero. Restricting the sampled leading terms to units costs at most \(n/q\) in event probability. [Rank bound](labelled-orbit-omissions/Green51RankedLabelDiscrepancies.lean) · [Unit-row transfer](labelled-orbit-omissions/Green51SparseOrbitLabelLaw.lean) · [Count law](SPARSE-ORBIT-POISSON.md)

The finite comparison uses inclusion–exclusion with a specified marked subset \(S\). For an arbitrary family of \(b\)-element sets, an extension \(R\) of size \(b+j\) receives weight equal to the number of family members contained in \(R\). This weight is at most \(\binom{b+j}{b}\), independently of the choice of family. At fixed \(b\), the limiting truncation bound at odd order \(j\) is \(2\lambda^{b+j}/(b!\,j!)\). A first-moment bound then removes the restriction on cardinality. This is the finite labelled analogue of the passage from factorial moment measures to exact point configurations. [Finite comparison](labelled-orbit-omissions/Green51FixedCardinalityEventBounds.lean) · [Total variation criterion](labelled-orbit-omissions/Green51FiniteSubsetVariation.lean) · [Last and Penrose, chapter 4](https://stoch.math.kit.edu/img/Last/lastpenrose2017.pdf) · [Kopyttsev on counts of constrained solutions](https://doi.org/10.4213/dm31)

Direct enumeration in \(\mathbb F_4,\mathbb F_8,\mathbb F_{16}\) compared the actual graph sumsets with the proposed labels in 300,976 point tests from 1,460 single rows. In \(\mathbb F_{16}\) at \(e=3\), there are 48 labels. After six rows the exact total variation, rounded to five decimal places, is \(0.04604\). A separate four-label test checked both sides of the marked inclusion–exclusion bounds across 786,432 choices of event, law and truncation order. The unrestricted Green 51 problem remains open.

Independent qualification checked 381 notebook source hashes and 384 kernel objects. There were 364 prior dependency-closed receipts and 20 fresh checks, including both pinned host modules and the literal comparison. The 17 new modules matched independently compiled objects byte for byte. All 78 new declarations and 1366 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51GraphOmissionVariation
~~~
