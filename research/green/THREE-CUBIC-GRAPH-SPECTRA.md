# Which joint frequencies can three cubic graph sumsets have?

Let \(K\) grow through binary fields of dimension \(m\). Choose any common nonzero cubic coefficient \(u\), any constants \(z_i\), and binary-linear maps \(L_i:K\to K\), all allowed to vary with \(K\). For the three graphs \(G_i=\{(x,ux^3+L_i(x)+z_i)\}\), sample a uniform displacement \((h,y)\) with \(h\ne0\). Its three bits record membership in the respective sums \(G_i+G_i\).

Let \(R\) be the largest of the three binary ranks of \(L_i+L_j\). Assume \(m-8R\to\infty\). Put \(D=\{0\}\cup\{2^{-j}:j=0,1,\ldots\}\). The possible limiting joint distributions have exactly the form
\[
 P(w)=\frac{1+(-1)^{w_1+w_2}x+(-1)^{w_1+w_3}y+(-1)^{w_2+w_3}z}{8},
 \qquad x,y,z\in D,\quad yz\le x,\;xz\le y,\;xy\le z.
\]
Every such law occurs along every growing sequence of binary fields, for any prescribed \(u\ne0\) and \(z_i\). For any continuous real function of the eight word frequencies, its possible limits are exactly its values on these laws. This covers a single statistic even when individual word frequencies do not converge.

In particular, all three sums miss a limiting fraction \((1+x+y+z)/8\). The minimum is \(1/8\), the maximum is \(1/2\), and the next largest value is \(3/8\). Each is attained. Three observed pair correlations identify the ranks: convergence to a law with finite rank triple \((a,b,c)\) is equivalent to eventual equality of all three ranks to \(a,b,c\). For example, the correlation of the first pair is recovered as \(4(P(000)+P(001))-1\).

## Realizing the distributions

The trace description of the cubic derivative gives an affine binary hyperplane on each nonzero row. The preceding joint pattern estimate leaves only the three pair characters, with coefficients \(2^{-a},2^{-b},2^{-c}\) up to errors tending to zero. Here \(a,b,c\) are the ranks of the three relative linear maps. Matrix differences with this distance belong to the classical bilinear-forms association scheme. [Bending and Fon-Der-Flaass](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v5i1r34/pdf) · [Delsarte](https://doi.org/10.1016/0097-3165%2878%2990015-8)

The finite rank triples obey the ordinary triangle inequalities. Conversely, every nonnegative integer triangle occurs in each binary space of dimension at least \(\lceil(a+b+c)/2\rceil\). Direct sums of coordinate projections realize the three side triples \((1,1,0),(1,0,1),(0,1,1)\). For odd perimeter, two maps from a two-dimensional block to the same line realize \((1,1,1)\). Padding gives maps on the requested field. To realize a zero limiting correlation, clip the three weights below at \(2^{-\lfloor m/16\rfloor}\); the common clipping preserves all three multiplicative inequalities and gives admissible finite ranks. Compactness then gives the converse for a single continuous statistic.

Exact finite checks covered 262,404 pairs of binary matrices, 3,497 admissible weight triples and 45,461 truncations. Direct graph enumeration checked the eight word frequencies against the three observed correlations on 255,936 nonvertical displacements in 240 field examples. The rank hypothesis concerns these graph families. Green 51 for arbitrary subsets remains open.

Independent qualification checked 207 notebook source hashes and 210 kernel objects. There were 182 prior dependency-closed receipts and 28 fresh checks, including both pinned host modules and the literal comparison. The 25 new modules matched independently compiled objects byte for byte. All 64 new declarations and 705 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51ThreeGraphOmissionSpectrum
~~~
