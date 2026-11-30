# Largest affine flats in the sumset of a uniform square-root sample

Let \(A\) be uniform among all \(2^{\lceil n/2\rceil}\)-element subsets of \(\mathbb F_2^n\), and let \(D(A)\) be the largest dimension of an affine flat contained in \(A+A\). Write \(L=\lfloor\log_2 n\rfloor\) and \(k=L+\lfloor\log_2(L+1)\rfloor+15\). For every sufficiently large \(n\),
\[
 \Pr\{D(A)< L-3\ \text{or}\ D(A)>k\}
 \le 2^{1-n\lfloor k/8\rfloor-\lfloor n/2\rfloor}.
\]
In particular \(D(A)/L\) converges in probability to \(1\), in both parities. The random choice ranges over the whole fixed-cardinality slice. Earlier dimension estimates in the notebook sampled the graph of a random function in a fixed coordinate chart. [All dimensions and convergence in probability](uniform-slice-affine-flats/Green51UniformFlatDimensionLaw.lean) · [Earlier graph model](RECTANGULAR-GRAPH-FLATS.md)

For the upper bound, assign one of \(M=2^{\lfloor n/2\rfloor}\) independent, equally likely colors to every point. Conditional on the size of one color class being its mean \(2^{\lceil n/2\rceil}\), that class has the required uniform law. Its mean is a mode of the binomial size distribution, so conditioning costs at most \(2^n+1\). The resulting upper-tail estimate already holds for \(n\ge 2^{40}\). [Conditioning argument](uniform-slice-affine-flats/Green51UniformSizeConditioning.lean) · [Finite upper tail](uniform-slice-affine-flats/Green51UniformSliceFlatTail.lean)

Fix a target affine flat. Its linear span has at most twice as many points. The two endpoints of every pair representing a target sum belong to a common coset of this span. A coset with two selected points contributes just one nonzero sum. Bounding both the largest coset occupancy and the number of cosets with at least three points leaves a prescribed family of sums to be seen in independent cosets. A finite coupon estimate bounds the probability of seeing this family. The estimate absorbs the conditioning factor and the number of possible affine targets. [Marked cells](uniform-slice-affine-flats/Green51MarkedCellOccupancy.lean) · [Single-flat estimate](uniform-slice-affine-flats/Green51UniformRootTargetTail.lean)

For the lower bound the Poisson law for the fraction of directions with no representations gives a positive density of represented sums with exponentially small failure probability on the square-root scale. The earlier deterministic affine-flat bound then applies to the observed double. Alon and Pham's Theorem 8 studies the length of progressions in a random sumset at square-root size over a prime cyclic group. The present statistic is affine dimension in the binary cube. [Lower tail](uniform-slice-affine-flats/Green51UniformSliceFlatFloor.lean) · [Poisson histogram](UNIFORM-POISSON-HISTOGRAM.md) · [Alon and Pham](https://arxiv.org/abs/2509.02561)

An independent enumeration checked every sample at dimensions two, three and four. Their largest-flat dimensions were respectively one, two and two across all 1,896 samples. In the separate example of four two-point cells with independent binary colors, the sole nonzero sum occurred in 175 of the 256 colorings.

Independent qualification checked 472 notebook source hashes and 475 kernel objects. There were 453 prior dependency-closed receipts and 22 fresh checks, including both pinned host modules and the literal comparison. The 15 new modules matched independently compiled objects byte for byte. All 56 new declarations and 1727 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51UniformFlatDimensionLaw
~~~
