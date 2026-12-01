# Which displacements do cubic graphs with Frobenius shears cover?

Let \(K=\mathbf F_{2^m}\). For a common nonnegative integer \(e\), take any finite family of functions
\[
 f_i(x)=u_i x^3+b_i x^{2^e}+z_i,\qquad u_i\ne0.
\]
The exponent, coefficients and number of functions may vary with the field. Write \(G_i\) for the graph of \(f_i\). At a uniformly sampled \((h,y)\) with \(h\ne0\), let \(w_i\) indicate membership in \(G_i+G_i\).

Define a binary linear map \(M:K^2\to\mathbf F_2^I\) by
\[
 M(s,t)_i=\operatorname{Tr}\!\left((b_i s+t)/u_i\right).
\]
Let \(r=\operatorname{rank}M\) and let \(c\) be the constant vector with entries \(1+\operatorname{Tr}(1)\). Whenever \(2(r+3)+6\lfloor\sqrt m\rfloor\le m\), the attainable words form exactly \(c+\operatorname{im}M\). In particular, the graph sumsets have a common nonvertical omission exactly when \(-c\in\operatorname{im}M\). In odd degree, any family covering every nonvertical displacement must satisfy \(m<2(r+3)+6\lfloor\sqrt m\rfloor\).

There is a separate quantitative statement for every \(m\ge2\). For every integer \(s\ge0\) with \(2s+6\lfloor\sqrt m\rfloor\le m\), the probability of each word differs from its mass under the uniform distribution on \(c+\operatorname{im}M\) by at most
\[
 (2^m-1)^{-1}+2^{1-s}.
\]
This bound is uniform over \(e\), the coefficients and the number of graphs.

## The multiplicative index

For \(h\ne0\), divide the vertical displacement by \(h^3\). The cubic derivative trace gives the membership vector \(c+M(h^{2^e-3},y/h^3)\), with negative exponents interpreted in \(K^\times\). Frobenius periodicity allows the proof to replace \(e\) by \(e+m\). For \(e\ge2\), put \(d=\gcd(2^m-1,2^e-3)\). If \(s=\lfloor\sqrt m\rfloor\), two different pairs \(0\le i,j\le s\) have equal \(i+ej\bmod m\). The integers \(2^i3^j\) at these two pairs are distinct, agree modulo \(d\), and are at most \(6^s\). Hence \(d\le6^s\) uniformly in the exponent.

Multiplication preserves the subgroup of powers. Parseval's identity for the additive trace characters then bounds each nontrivial sum over the nonzero power map by \(d\sqrt{|K|}\). Fourier inversion on the word space compares its cell masses to those of \(M\). Gaussian elimination gives the ideal mass \(2^{-r}\) on its image. The stated dimension condition makes the per-word error strictly smaller than that mass. The cubic derivative and the additive-character estimates have classical antecedents. [Bending and Fon-Der-Flaass](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v5i1r34/pdf) · [Kurlberg on exponential sums over finite-field subgroups](https://kurlberg.github.io/eprints/short_expsum.pdf)

Finite checks covered 33,120 index comparisons, 7,599 trace estimates and 4,050 derivative rows on 753,204 physical displacements. The original Green 51 problem for arbitrary sets remains open.

Independent qualification checked 195 notebook source hashes and 198 kernel objects. There were 178 prior dependency-closed receipts and 20 fresh checks, including both pinned host modules and the literal comparison. The 17 new modules matched independently compiled objects byte for byte. All 42 new declarations and 676 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51FrobeniusRankCoverCriterion
~~~
