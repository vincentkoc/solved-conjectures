# Waiting time for cubic graph covers with a sparse power image

Let \(K=\mathbb F_{2^m}\), \(q=2^m\), and \(m\ge2\). For row \(i\), choose \((u_i,b_i)\) independently and uniformly in \(K^\times\times K\) and prescribe any \(z_i\in K\). Let \(\Gamma_i\) be the graph of \(u_i x^3+b_i x^{2^e}+z_i\). Write \(P(n)\) for the probability that \(\bigcup_{i=1}^n(\Gamma_i+\Gamma_i)\) covers \(K^\times\times K\). Put
\[
H=\{t^{2^{e+m}-3}:t\in K^\times\},\qquad M=q|H|.
\]
Whenever \(m\to\infty\) and \(|H|/q\to0\), one has
\[
\sum_{n=0}^{\infty}\left|P(n)-(1-2^{-n})^M\right|\longrightarrow0.
\]
The exponent \(e\) may vary with the field. Both parities of \(m\) are allowed. The reference probability is the chance that each of \(M\) independent fair coins has shown heads at least once in \(n\) rounds. [Stopping-time comparison](sparse-cover-time/Green51SparseCoverWaitingMeans.lean) · [Finite coin experiment](sparse-cover-time/Green51IndependentCoinStoppingModel.lean)

In particular the expected number of graph rows needed for coverage satisfies
\[
\mathbb E T=\sum_{j=1}^M(-1)^{j+1}\binom Mj\,\frac{1}{1-2^{-j}}+o(1).
\]
The expectation is the limit of the uniform means of the stopping times capped at every successive finite horizon. The displayed sum is the classical mean of the maximum of \(M\) independent geometric waiting times. The graph proof transfers that mean despite the dependence among its \(M\) tests. [Finite formula](sparse-cover-time/Green51SparseGraphWaitingFormula.lean) · [Eisenberg (2008)](https://doi.org/10.1016/j.spl.2007.05.011)

For \(x=M2^{-n}\), the finite bounds \(1-x\le P(n)\) and \(P(n)(1+x)\le1\) control both ends of the range. Any prefix at which \(|P(n)-e^{-x}|\ge\delta>0\) has \(\delta\le x\le1/\delta\). A subsequence would therefore have a positive finite limiting load, where the sparse-power Poisson law forces the error to vanish. This proves uniform convergence over *all* prefix lengths without having to choose a limiting load in advance. The independent coin probability differs from \(e^{-x}\) by at most \(8/M\) for \(M\ge2\). [Uniform exponential approximation](sparse-cover-time/Green51AllSparsePrefixProbabilities.lean) · [Independent approximation](sparse-cover-time/Green51GeometricMaximumApproximation.lean) · [Poisson law for the graph tests](SPARSE-ORBIT-POISSON.md)

Center the prefix index at \(s=\lfloor\log_2 M\rfloor\). Above \(s\), the absolute discrepancy at \(s+b\) is at most \(2^{1-b}\). Below \(s\), the discrepancy at \(s-b\) is at most \(2^{-b}\). These summable bounds upgrade the uniform limit to the sum over all prefixes, even with any fixed polynomial weight in the distance from the center. [Centered bounds](sparse-cover-time/Green51IndependentPrefixComparison.lean) · [Weighted comparison](sparse-cover-time/Green51WeightedSparseStoppingErrors.lean)

Direct enumeration formed each sumset from its graph points and intersected the sets of still-uncovered displacements. In \(\mathbb F_{16}\) at \(e=3\) there are 48 tests and 18,548 reachable states. The exact mean is \(3{,}568{,}917{,}329/515{,}170{,}123\), approximately \(6.927648\). The independent model has mean \(6.932681\). Checks in \(\mathbb F_4,\mathbb F_8,\mathbb F_{16}\) tested the finite discrepancy bounds at all 17 prefixes from zero through sixteen and checked the independent mean by a second recurrence on the number of unseen coins. The unrestricted Green 51 problem remains open.

Independent qualification checked 730 notebook source hashes and 733 kernel objects. There were 364 prior dependency-closed receipts and 369 fresh checks, including both pinned host modules and the literal comparison. The 9 new modules matched independently compiled objects byte for byte. All 49 new declarations and 2553 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51SparseGraphWaitingFormula
~~~
