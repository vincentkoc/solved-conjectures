# Joint membership patterns of cubic graph sumsets

Let \(K\) have \(q=2^m\) elements. For \(i=1,\ldots,k\), take the graph \(G_i\) of \(f_i(x)=u_ix^3+L_i(x)+z_i\), where \(u_i\ne0\) and the \(L_i\) are binary-linear. A uniform displacement \((h,y)\), \(h\ne0\), has membership word \(w\) if its membership in \(G_i+G_i\) agrees with the \(i\)th bit of \(w\) for every \(i\).

For \(S\subseteq[k]\) put \(a(S)=\sum_{i\in S}1/u_i\) and \(D(S)=|\{\sum_{i\in S}L_i(x)/u_i:x\in K\}|\). Suppose \(D(S)\le2^R\) whenever \(a(S)=0\). For fixed \(k\), if \(m-8R\to\infty\), the frequency of each word differs by \(o(1)\) from
\[
 2^{-k}\sum_{a(S)=0}
 \frac{(-1)^{\sum_{i\in S} w_i+|S|(1+\operatorname{Tr}(1))}}{D(S)}.
\]
The error tends to zero uniformly over all words. The formula allows either parity of \(m\), and the maps can vary with the field. Only subsets satisfying the displayed binary relation contribute. In particular the individual maps may have full rank.

For two graphs with the same cubic coefficient, the omitted proportion is \((1+D^{-1})/4+o(1)\), where \(D=|\operatorname{im}(L_1+L_2)|\). With independent reciprocals \(1/u_i\), every nonzero row has exactly \(q/2^k\) occurrences of each word, for every choice of the additive maps. For bounded Frobenius perturbations there is also a one-sided \(2^{-k}-o(1)\) lower bound on the omitted fraction along odd binary degrees when \(m-2^{r+3}R\to\infty\).

## The count

For a fixed \(h\ne0\), write \(y=th^3\). Each bit is an affine binary trace function of \(t\). Its linear part is \(\operatorname{Tr}(t/u_i)\); its offset uses \(L_i(h)\) and \(\operatorname{Tr}(1)\). The attainable words form a translate of the image of this vector of linear forms. Every attainable word occurs the same number of times, and the relations \(a(S)=0\) determine membership in the image. The derivative hyperplanes of the Gold cubic are classical. [Bending and Fon-Der-Flaass](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v5i1r34/pdf)

After averaging over \(t\), the surviving binary characters correspond to those same relations. For each \(S\), the zero fibre of \(\sum_{i\in S} L_i(h)/u_i\) contributes exactly \(1/D(S)\). The mixed inverse-cubic estimate bounds the sum over the other fibres by a quantity tending to zero when \(D(S)^8/q\to0\). Omitting the row \(h=0\) changes a normalized cell frequency by at most \(1/(q-1)\). Fourier inversion gives the formula above directly for the graph self-sumsets.

Direct enumeration over six binary fields checked 28,800 row-pattern counts on 170,688 displacements and 960 reference probabilities on the independent model. This calculation concerns the displayed graph families. Green 51 for arbitrary sets stays open.

Independent qualification checked 182 notebook source hashes and 185 kernel objects. There were 164 prior dependency-closed receipts and 21 fresh checks, including both pinned host modules and the literal comparison. The 18 new modules matched independently compiled objects byte for byte. All 43 new declarations and 641 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51IndependentCubicPatternCounts
~~~
