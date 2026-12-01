# Low-rank perturbations of cubic graph sumsets

Let \(K\) have order \(q=2^m\), with \(m\) odd. On \(K^2\), take \(k\ge1\) graphs of functions
\[
x\longmapsto P_i(x)+(Lx)_i+H(x).
\]
Here \(H:K\to K\) is any additive map, common to the graphs. The binary-linear map \(L:K\to K^k\) has image dimension at most \(R\). Each polynomial has support in \(\{0,1,2,3\}\cup\{2^{j+2}:0\le j\le r\}\). Its cubic coefficient may vanish. Each \(P_i\), \(L\) and \(H\) may depend on the field.

Among displacements \((h,y)\) with \(h\ne0\), count the points missing from every graph self-sumset. For fixed \(k,r\), the minimum divided by \((q-1)q\) tends to \(2^{-k}\) whenever \(m-2^{r+3}R\to\infty\). This allows a growing residual rank and places no bound on the common map. The rank condition is sufficient. Green 51 for arbitrary subsets remains open.

## Counting the missing displacements

For \(h\ne0\), the derivative of \(ux^3\) is an affine translate of a binary hyperplane when \(u\ne0\). An additive perturbation translates that row by its value at \(h\). A common perturbation sends every displacement \((h,y)\) to \((h,y+H(h))\) at once, giving an exact bijection before minimization. The affine-hyperplane description of derivatives of binary cubics belongs to the classical theory of crooked functions. [Bending and Fon-Der-Flaass](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v5i1r34/pdf)

For the remaining maps, normalize the second coordinate by \(h^3\) and expand the indicator of the missing rows in binary characters. A scalar projection of the perturbation takes at most \(2^R\) values. On an active fibre, the new oscillatory factor is the additive character of \(a(h^{-1})^3+b h^{-1}\). Averaging over dilations reduces its cube moment to the cubic character sum with linear twist. For \(a\ne0\), that sum has absolute value at most \(2\sqrt q\). Poles and exceptional cubes contribute a bounded error at fixed \(r\). The neutral fibre uses a Fourier expansion of a linear kernel, together with the Frobenius-shear lower estimate. The resulting error tends to zero when \(2^{2^{r+3}R}/q\to0\).

There are at most \((k+1)q\) points to discard for the zero first coordinate and graphs with vanishing cubic coefficient. The unperturbed cubic examples give the matching upper bound.

The finite checks used 240 graph families over the fields of orders 2, 8, 32 and 128. Direct image enumeration agreed with the trace test on 19,920 derivative rows and with the joint omission count across 1,038,360 displacements. All 17,306 nonzero-leading cubic character sums tested satisfied the stated bound.

Independent qualification checked 192 notebook source hashes and 195 kernel objects. There were 0 prior dependency-closed receipts and 195 fresh checks, including both pinned host modules and the literal comparison. The 21 new modules matched independently compiled objects byte for byte. All 50 new declarations and 662 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51RelativeShearOmissionLimit
~~~
