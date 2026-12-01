# Poisson coverage for cubic graphs with a sparse power image

Let \(K=\mathbb F_{2^m}\), \(q=2^m\), and \(m\ge2\). Choose \(n\) independent uniform pairs \((u_i,b_i)\in K^\times\times K\), and prescribe any constants \(z_i\in K\). Write \(\Gamma_i\) for the graph of \(x\mapsto u_i x^3+b_i x^{2^e}+z_i\). Define
\[
H=\{x^{2^{e+m}-3}:x\in K^\times\},\qquad h=|H|.
\]
Along any sequence with \(m\to\infty\), \(h/q\to0\) and \(qh/2^n\to\lambda\in(0,\infty)\),
\[
\Pr\!\left[K^\times\times K\ \subseteq\ \bigcup_{i=1}^n(\Gamma_i+\Gamma_i)\right]
\longrightarrow e^{-\lambda}.
\]
The exponents, sample sizes, and offsets may all vary with the field. The statement covers both parities of \(m\). [Graph-sumset probability](sparse-orbit-poisson/Green51SparsePowerCoverLaw.lean)

There are \(qh\) trace tests indexed by \(H\times K\). For each fixed \(b\ge0\), the probability that exactly \(b\) tests survive tends to \(e^{-\lambda}\lambda^b/b!\). A surviving test certifies a failure of coverage. The original graph event is exactly the zero-survivor event after a bijective change of the row coordinates. [Trace tests](sparse-orbit-poisson/Green51SparsePuncturedTraceLaw.lean) · [Original event](sparse-orbit-poisson/Green51SparsePowerCoverLaw.lean)

To see the limit on explicit fields, take \(e=i+3\), \(t=2^e-3\), \(m=2e\varphi(t)\), and \(n=2m-e+b\) for any fixed integer \(b\ge0\). Euler's theorem gives \(t\mid 2^m-1\), and the power map has image of size \((2^m-1)/t\). Here \(qh/2^n\to 2^{-b}\), so the limiting cover probability is \(\exp(-2^{-b})\). This includes \(e^{-1}\) at \(b=0\). Lean checks the limit on the actual Galois fields of those degrees. [Power index](sparse-orbit-poisson/Green51RealizedSparsePowerIndices.lean) · [Realized limits](sparse-orbit-poisson/Green51RealizedSparseCoverWindows.lean)

For every translate \(a\in K\), the fraction of pairs \(x,y\in H\) with \(x+y+a\in H\) is at most \(h/q+\sqrt q/h\). Parseval's identity and the nontrivial Fourier coefficient bound for the power image give this estimate. The arithmetic bound on the index of this particular image ensures \(\sqrt q/h\to0\). [Triple count](sparse-orbit-poisson/Green51PowerOrbitTripleBound.lean) · [Index estimate](sparse-orbit-poisson/Green51FrobeniusCriticalScales.lean)

In the binomial moment of order \(r\), a full-rank tuple contributes \(2^{-rn}\) in the uniform binary trace model. For a distinct tuple of lower rank \(d\), one entry is the sum of at least two basis elements. Fixing its other coefficients reduces the count to a translated pair test, uniformly in the translate. This makes the lower-rank contribution vanish at each fixed order. Restricting the sample to unit leading coefficients changes each event probability by at most \(n/q\), which tends to zero at the stated scale. Kopyttsev and Mikhailov developed Poisson limit theorems for solutions of random linear inclusions. The specialization here verifies the counting hypothesis for \(H\times K\) and transfers the result to the cubic graph covers. [Rank counts](sparse-orbit-poisson/Green51RankStratifiedPatternCounts.lean) · [Moment limit](sparse-orbit-poisson/Green51SparseUniformPoissonLaw.lean) · [Kopyttsev and Mikhailov (2010)](https://doi.org/10.4213/dm1091)

Exact finite enumerations checked 2,840 translates across 26 power images, 397,576 small binary constraint systems, and 16 moment comparisons against 8,704 ordered pairs of sample rows. An integer calculation checked the power index at 12 field degrees and the exact critical ratios at 84 parameter choices. The unrestricted Green 51 conjecture remains open.

Independent qualification checked 366 notebook source hashes and 369 kernel objects. There were 275 prior dependency-closed receipts and 94 fresh checks, including both pinned host modules and the literal comparison. The 28 new modules matched independently compiled objects byte for byte. All 126 new declarations and 1300 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51RealizedSparseCoverWindows
~~~
