# Preselected cubic shears with a growing erasure budget

In a binary field \(K=\mathbb F_{2^m}\), draw \(n\) independent uniform pairs \((u_i,b_i)\in K^\times\times K\). The corresponding graphs \(y=u_i x^3+b_i x^{2^e}+z_i\) leave a random set of nonvertical displacement labels uncovered. Write \(\mu\) for the expected number of those labels. A preselected list of shears succeeds if a final graph can leave any prescribed subset uncovered, for every nonzero leading coefficient and every final translation. An adversary may delete entries from the list after seeing the list and the sampled graphs. The list must work for all permitted deletions simultaneously. [Physical correction rule](preselected-erasure-libraries/Green51BlindShearTransform.lean)

In the sparse power-image regime there are prefix lengths \(n\le2m\) with \(\mu\to\infty\). For every integer deletion budget \(d=o(\mu)\), one can select a deterministic list of length \(t=(1+o(1))\mu\) before drawing the graphs. Its probability of failure tends to zero for any translations of the initial graphs, including translations chosen after the sample. Conversely, whenever \(\max(t-d,0)\le(1-\varepsilon)\mu\) eventually for fixed \(\varepsilon>0\), the probability of success of every preselected list tends to zero. Appending any fixed number of ordinary random graphs still gives covering probability tending to zero. The theorem also gives a concrete sequence of binary fields and exponents realizing these limits. [Window theorem](preselected-erasure-libraries/Green51OfflineErasureWindow.lean) · [Field sequence](preselected-erasure-libraries/Green51PreselectedErasureLibraries.lean)

The transfer works for any original list of \(s\) vectors in a binary vector space. Use a single binary matrix whose coefficient vectors still span \(\mathbb F_2^s\) after every allowed deletion. Applying the original list's synthesis map to those vectors preserves the entire original span, even when the original list has dependencies. This gives an exact simultaneous comparison for every realization of the graphs. [Span after deletion](preselected-erasure-libraries/Green51ShearLibraryInsurance.lean)

For \(s\to\infty\), the minimum length of a matrix with this universal spanning property is asymptotic to \(s\) exactly when \(d=o(s)\). The Singleton bound gives the necessary condition. For the converse put \(V(n,d)=\sum_{j=0}^d {n\choose j}\). A random matrix gives a feasible length whenever \((2^s-1)V(n,d)<2^n\). Thus \(s+1+\lfloor\log_2 V(2s,d)\rfloor\) suffices when the added length is at most \(s\). The binomial entropy estimate makes the added length \(o(s)\) for sublinear deletions. This is the classical random linear code argument, applied before the random graph sample. [Universal minimum](preselected-erasure-libraries/Green51LeastUniversalShearInsurance.lean) · [Finite volume bound](preselected-erasure-libraries/Green51ShearInsuranceVolume.lean) · [Rate equivalence](preselected-erasure-libraries/Green51OptimalInsuranceRate.lean) · [Prior random-matrix analysis](ERASURE-RESILIENT-SHEAR-LIBRARIES.md)

A finite check searched 3,625 matrices over message dimensions one through three and budgets zero through three. For a shortest successful matrix in each of the 12 cases, all 7,000 bank and deletion tests in a two-dimensional binary output space preserved the original span. The unrestricted Green 51 problem remains open.

Independent qualification checked 828 notebook source hashes and 831 kernel objects. There were 818 prior dependency-closed receipts and 13 fresh checks, including both pinned host modules and the literal comparison. The 10 new modules matched independently compiled objects byte for byte. All 22 new declarations and 2901 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51LeastUniversalShearInsurance
~~~
