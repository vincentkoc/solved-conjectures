# Sumset densities attainable inside a random binary set

Let \(N=2^n\). Choose \(P\) uniformly among the \(s\)-element subsets of \(\mathbb F_2^n\). Its subsamples of exactly \(t\) labels realize the finite set of densities
\[
\mathcal D_t(P)=\{\,|B+B|/N:B\subseteq P,\ |B|=t\,\}.
\]
Suppose \(n,t\to\infty\) and \(t\le s\le N\). If \(t^2/(2N)\to\nu>0\), then for every \(\varepsilon>0\) a typical \(P\) realizes a density within \(\varepsilon\) of **every** point in \([0,1-e^{-\nu}]\) if and only if \(s/t\to\infty\). Other densities can be attainable. If \(t^2/N\to\infty\), the same condition is necessary and sufficient for \(\mathcal D_t(P)\) to converge in probability to \([0,1]\) in Hausdorff distance. [Critical interval](thinned-sumset-intervals/Green51CriticalThinningInterval.lean) · [Supercritical interval](thinned-sumset-intervals/Green51ThinningSpectrum.lean)

There is also a criterion for the lower endpoint alone. For arbitrary \(1\le t\le s\le N\) as \(n\to\infty\),
\[
\min\mathcal D_t(P)\longrightarrow 0\text{ in probability}
\quad\Longleftrightarrow\quad
\min\{t^2/N,\ t/s\}\longrightarrow0 .
\]
When the right side holds, the convergence is uniform over **all** parents of the specified size. [Minimum density](thinned-sumset-intervals/Green51VanishingThinningFloor.lean)

## A finite supply of labels

Fix an integer \(r\ge0\). At the critical scale \(t^2/(2N)\to\nu>0\), the condition \(2^rt\le s\) gives the interval
\[
 [\ell,u]=\left[\frac{1-e^{-2^r\nu}}{2^r},\,1-e^{-\nu}\right].
\]
For each fixed \(\delta>0\), with probability tending to one **every** \(z\in[\ell+\delta,u-\delta]\) admits a \(t\)-element \(B\subseteq P\) with \(zN\le |B+B|\le zN+t\). Already at \(s=2t\) the interval has width \((1-e^{-\nu})^2/2\). [Endpoints](thinned-sumset-intervals/Green51SubsampleSpectrumLimit.lean) · [Interior approximation](thinned-sumset-intervals/Green51InteriorThinningMesh.lean)

A typical parent contains a typical \(t\)-set of the full cube. Partition the cube into \(2^r\) parallel affine subspaces. Some cell contains at least \(t\) labels. An incidence count on the possible cell occupancies shows that a typical parent also contains a \(t\)-set typical for such a cell. Inside the cell the density parameter is \(2^r\nu\), and its double sumset occupies at most one \(2^{-r}\) fraction of the cube. To pass between the two witnesses, exchange labels one at a time while keeping the size exactly \(t\). At each exchange the sumset cardinality can increase by at most \(t\). [Conditional count](thinned-sumset-intervals/Green51ConditionedSubsamples.lean) · [Occupied cells](thinned-sumset-intervals/Green51HeavyCellSampling.lean) · [Exchange bound](thinned-sumset-intervals/Green51SliceIntermediateValues.lean) · [Uniform-slice density](UNIFORM-POISSON-HISTOGRAM.md)

## The obstruction to reaching zero

Write \(w_P(d)=|P\cap(d+P)|\) and \(E(P)=\sum_d w_P(d)^2\). Cauchy–Schwarz gives \(t^4\le |B+B|E(P)\) for every \(t\)-element \(B\subseteq P\). For \(s\ge4\), the second moment on the uniform slice gives \(\mathbb E E(P)\le3s^2+s^4/N\). Hence
\[
 t^4\Pr[\min\mathcal D_t(P)\le\varepsilon]\le\varepsilon(3Ns^2+s^4).
\]
Conversely a \(t\)-set has at most \(t^2\) sums, and a sufficiently occupied cell makes all its sums lie in a single subspace. At the other endpoint, a uniform \(t\)-set misses a fraction at least \(\varepsilon\) with probability at most \(3N/(\varepsilon t^2)\) for \(t\ge4\). [Subsample energy](thinned-sumset-intervals/Green51SubsampleEnergyFloor.lean) · [Slice second moment](thinned-sumset-intervals/Green51SliceSumsetEnergyMean.lean) · [Lower tail](thinned-sumset-intervals/Green51SmallThinningProbability.lean) · [Saturation](thinned-sumset-intervals/Green51DenseSliceSaturation.lean)

Finite enumeration checked 1,262,240 nested parent–subsample pairs across four parameter choices and the energy estimate on all 65,812 subsets in dimensions one through four. In dimension four all 12,870 eight-element parents have both a four-element subsample with four sums and one with seven sums. The original Green 51 question concerns worst-case affine dimension. [Deletion radius for larger retained samples](UNIFORM-DELETION-RADIUS.md)

Independent qualification checked 478 notebook source hashes and 481 kernel objects. There were 459 prior dependency-closed receipts and 22 fresh checks, including both pinned host modules and the literal comparison. The 19 new modules matched independently compiled objects byte for byte. All 67 new declarations and 1758 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51ThinningSpectrum
~~~
