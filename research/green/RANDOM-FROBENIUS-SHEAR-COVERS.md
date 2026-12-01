# Random Frobenius shears and coverage by graph sumsets

Let \(K=\mathbf F_{2^m}\), with \(m\ge3\) odd. For each index \(i\), prescribe \(u_i\ne0\) and \(z_i\) in \(K\). Sample the coefficients \(b_i\) independently and uniformly from \(K\). Write \(P\) for the probability that the sumsets of the individual graphs of \(u_i x^3+b_i x^{2^e}+z_i\) with themselves together cover every \((h,y)\) with \(h\ne0\).

Let \(B(t)_i=\operatorname{Tr}(t/u_i)\) and let \(\ell\) be the codimension of its image in \(\mathbf F_2^I\). Put \(H=\{h^{2^{e+m}-3}:h\in K^\times\}\). The exact probability is
\[
  P=\sum_{D\subseteq H}(-1)^{|D|}\,2^{-\ell\dim_{\mathbf F_2}\langle D\rangle}.
\]
The graph derivative turns each \(b_i\) into the trace functional \(x\mapsto\operatorname{Tr}(b_i x/u_i)\). These are independent uniform linear functionals. A prescribed set \(D\) survives in the kernel of the quotient map with probability \(2^{-\ell\dim\langle D\rangle}\). Full coverage occurs when no point of \(H\) survives. Inclusion–exclusion gives the displayed evaluation of the characteristic polynomial, as in the critical theorem of Crapo and Rota. [Crapo and Rota, chapter 16](https://mitpress.mit.edu/9780262530163/on-the-foundations-of-combinatorial-theory/) · [Exact graph probability](random-frobenius-shear-covers/Green51RandomShearCoverageLaw.lean)

For \(a=2^{-\ell}\) and \(\mu=|H|a\), the number of surviving points of \(H\) has mean \(\mu\) and variance \(\mu(1-a)\). Two distinct nonzero binary vectors are linearly independent, so their survival events are pairwise independent. Cauchy–Schwarz on the nonzero support of the count gives
\[
  1-\mu\ \le P\ \le\ \frac{1-a}{\mu+1-a}.
\]
Consequently \(P\le2^{-t}\) whenever \(\ell+3\lfloor\sqrt m\rfloor+t+1\le m\), uniformly in the Frobenius exponent. If \(\ell\ge m+t\), the failure probability is at most \(2^{-t}\). The first inequality uses the multiplicative index bound \(\gcd(2^{e+m}-3,2^m-1)\le6^{\lfloor\sqrt m\rfloor}\). [Moments](random-frobenius-shear-covers/Green51RandomShearOmissionMoments.lean) · [Uniform transition](random-frobenius-shear-covers/Green51FrobeniusRandomTransition.lean)

For \(s=6j+1\), \(m=117s\) and \(e=15\), a deterministic choice of at most \(78s+1\) graphs covers every nonvertical point. With \(78s+1\) graphs and any prescribed nonzero leading coefficients, uniform shears succeed with probability at most \(65{,}530\,2^{-39s}\). Here the index divides \(2^{15}-3=32{,}765\). [Subfield construction](POWER-SUBSPACE-COVER-BUDGETS.md) · [Random upper bound](random-frobenius-shear-covers/Green51RandomSubfieldSeparation.lean)

Direct graph addition over \(\mathbf F_8\) agreed with the probability formula in 45 tests covering 2,696,088 labelled families. With four identical leading coefficients and \(e=2\), exactly 1,344 of 4,096 shear tuples covered. The arbitrary-set question in Green 51 remains open.

Independent qualification checked 257 notebook source hashes and 260 kernel objects. There were 220 prior dependency-closed receipts and 40 fresh checks, including both pinned host modules and the literal comparison. The 14 new modules matched independently compiled objects byte for byte. All 32 new declarations and 865 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51RandomShearCoverLaws
~~~
