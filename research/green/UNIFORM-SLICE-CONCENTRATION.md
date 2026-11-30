# Concentration of the representation histogram on a uniform slice

Take \(N=2^n\), choose \(A\subseteq\mathbb F_2^n\) uniformly among all \(s\)-element subsets, and let \(Y_h=|\{a:|A\cap(A+a)|\ge h\}|\). The mean in each formula is the ordinary mean on this fixed-size sample. The calculation includes \(a=0\) and the threshold \(h=0\).

For \(1\le s\le N\), \(s^2\le KN\), \(\varepsilon>0\), choose an integer \(H\ge K/\varepsilon\) and \(0<\eta\le1\) with \(2\eta K\le\varepsilon\). Then
\[
 \Pr\!\left(\exists h\in\mathbb N:\ |Y_h-\mathbb E Y_h|\ge\varepsilon N\right)
 \le 2(H+1)\exp\!\left(-\frac{\eta\varepsilon N}{2s}\right).
\]
Thus every \(s=O(\sqrt N)\) has simultaneous concentration across the whole histogram. For \(s^2\le2N\) and a tolerance of \(N/10\), the bound is \(42\exp(-N/(800s))\). The [preceding polynomial](UNIFORM-SLICE-SPECTRUM.md) computes each centering mean exactly. [Exponential bound](uniform-slice-concentration/Green51SliceExponentialTails.lean)

Inserting \(x\) into a set \(T\) can add at most \(|T|\) nonzero elements to a popular layer. Each new sum lies in \(x+T\). Replacing one point of an \(s\)-element set therefore changes any layer cardinality by at most \(s-1\). The zero direction has multiplicity \(s\) on the whole slice. Independent enumeration checked the bound for every swap in dimensions two, three and four, with 1,967,896 comparisons. In dimension four a swap achieves the bound at sizes four, six, seven and eight. [Single-point changes](uniform-slice-concentration/Green51PopularLayerSwap.lean)

The finite proof averages over one-point extensions of a uniform smaller subset. The extension average inherits the same exchange bound, and the centered exponential estimate iterates over the \(s\) choices. A separate second-moment calculation gives \(\operatorname{Var}(Y_h)\le s(s-1)^2\) at all sizes. Finally \(hY_h\le s^2\) follows by counting ordered pairs, so only a finite initial range of thresholds needs a union bound. Concentration on random permutations and their slices is classical. [Subset exponential moment](uniform-slice-concentration/Green51SubsetExponentialBound.lean) · [Variance](uniform-slice-concentration/Green51SlicePopularDeviations.lean) · [Łuczak and McDiarmid, *Concentration for locally acting permutations*](https://doi.org/10.1016/S0012-365X(02)00628-3)

Green 51 asks for a worst-case guarantee on affine dimension. This result concerns cardinalities of popular layers in the uniform fixed-size model. [Pinned Green 51 problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

Independent qualification checked 332 notebook source hashes and 335 kernel objects. There were 319 prior dependency-closed receipts and 16 fresh checks, including both pinned host modules and the literal comparison. The 13 new modules matched independently compiled objects byte for byte. All 38 new declarations and 1189 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51SliceExponentialTails
~~~
