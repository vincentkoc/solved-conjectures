# Choosing cubic shears before the sample is drawn

Let \(K=\mathbb F_{2^m}\). The first \(n\) graphs have equations \(y=u_i x^3+b_i x^{2^e}+z_i\), with independent uniform \((u_i,b_i)\in K^\times\times K\). Their sumsets leave some nonvertical displacements uncovered. Displacements with the same label \((h^{2^{e+m}-3},y/h^3)\) behave identically. Write \(S\) for the set of surviving labels and \(\mu=\mathbb E|S|\).

Choose \(t\) field elements before drawing the graphs, and let \(U\) be their binary span. After observing the sample, a final graph with any prescribed leading coefficient \(a\ne0\) may use a shear in \(aU\). Success means that every subset of \(S\) can be left uncovered, for every \(a\) and every translation of the final graph. The chosen generators are common to all leading coefficients. The first translations can depend on the sample. [Physical criterion](preselected-shear-budgets/Green51PhysicalShearLibrary.lean)

At a prefix with \(s=|S|\) linearly independent horizontal labels, the exact success probability for \(s+b\) uniform independent generator draws is
\[
\prod_{j=0}^{s-1}(1-2^{-(b+1+j)}).
\]
Fewer than \(s\) generators always fail. This is the full-rank probability of a rectangular binary matrix. The trace equations for the original graph shears give its entries and their joint distribution. [Trace matrix](preselected-shear-budgets/Green51GeneratedShearMatrix.lean) · [Rank law](preselected-shear-budgets/Green51ShearLibraryRankLaw.lean) · [Fulman and Goldstein](https://doi.org/10.1214/13-AOP889)

Suppose \(m\to\infty\) and the image of the \((2^{e+m}-3)\)-power map has size \(o(|K|)\). There are deterministic prefix lengths \(n\le2m\) with \(\mu\to\infty\) and deterministic generator lists of length \(t\sim\mu\) that succeed with probability tending to one. For each fixed \(\delta>0\), every list of length at most \((1-\delta)\mu\) eventually succeeds with probability tending to zero. The upper bound uses \(\lceil\mu+w\rceil+\lceil w\rceil\) generators whenever \(w\to\infty\) and \(\mu/w^2\to0\). On the same prefixes, any fixed number of additional independent random graphs still fails to cover with probability tending to one. The notebook includes an explicit sequence of finite fields realizing this regime. [Finite bounds](preselected-shear-budgets/Green51OfflineCorrectionBounds.lean) · [Budget window](preselected-shear-budgets/Green51OfflineShearBudgetWindow.lean) · [Realized sequence](preselected-shear-budgets/Green51PreselectedShearDimension.lean)

Finite calculations over fields of sizes 4, 8 and 16 compared 1,280 conditional probabilities with independent horizontal labels and 1,292 with dependent labels. Enumeration by generator multiplicity represented 184,251,486 ordered draws. Direct graph tests checked 16,112 physical fibres. The unrestricted Green 51 problem remains open.

Independent qualification checked 783 notebook source hashes and 786 kernel objects. There were 771 prior dependency-closed receipts and 15 fresh checks, including both pinned host modules and the literal comparison. The 12 new modules matched independently compiled objects byte for byte. All 40 new declarations and 2748 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51PreselectedShearDimension
~~~
