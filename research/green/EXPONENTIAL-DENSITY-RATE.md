# Green 51 at exponential densities

Let \(d(n,\alpha)\) denote the guaranteed dimension of an affine subspace in \(A+A\) for binary sets \(A\) of density at least \(\alpha\). For every \(h>0\) there is a number \(f(h)\in[0,1]\) such that
\[
 \frac{\log(1/\alpha_n)}n\longrightarrow h
 \quad\Longrightarrow\quad
 \frac{d(n,\alpha_n)}n\longrightarrow f(h)
\]
for every eventually positive sequence \(\alpha_n\). The function \(f\) is convex and nonincreasing on \([0,\infty)\), and continuous at each \(h>0\). Natural logarithms are used throughout. [Joint statement](exponential-density-rate/Green51ExponentialSumsetRate.lean) · [Moving densities](exponential-density-rate/Green51MovingExponentialDensity.lean)

The rate has the finite-block formula
\[
 f(h)=\inf_{m\ge1}\frac{d(m,e^{-hm})}{m}.
\]
For \(h\ge(\log 2)/2\), \(f(h)=0\). In particular the guaranteed dimension is \(o(n)\) when the required number of points is \(2^{\,n/2+o(n)}\), allowing the exponent to approach \(n/2\) from either side. For some absolute \(c,h_0>0\),
\[
 1-f(h)\ge c\sqrt{h\log(1/h)} \qquad(0<h<h_0).
\]
This bounds the rate on an interval where the exact function is still undetermined by these arguments. [Finite-block formula](exponential-density-rate/Green51ExponentialDensityLimit.lean) · [Square-root boundary](exponential-density-rate/Green51SquareRootDensityBoundary.lean) · [Small exponents](exponential-density-rate/Green51SmallExponentialRates.lean)

## Proof

The product of sets of densities at least \(\alpha,\beta\) has density at least \(\alpha\beta\). An affine flat in its doubled set projects to flats in each coordinate sumset, and its dimension is bounded by the sum of their dimensions. This gives subadditivity for \(d(n,e^{-hn})\). Fekete's lemma gives the infimum formula and convergence at a fixed exponent. Taking two blocks in proportions \(1-a,a\) and rounding their lengths downward on the more expensive block gives convexity. Monotonicity and interior continuity then transfer the limit to varying exponents. [Product inequality](exponential-density-rate/Green51SumsetDimensionProducts.lean) · [Block proportions](exponential-density-rate/Green51DensityTimeSharing.lean) · [Mathlib's Fekete lemma](https://leanprover-community.github.io/mathlib4_docs/Mathlib/Analysis/Subadditive.html#Subadditive.tendsto_lim)

For the zero boundary, the notebook's earlier random-image construction at two summands gives sets of size \(2^{bs}\) in dimension \((2b+1)s\), with the dimension of every affine flat in the sumset bounded independently of \(s\). The corresponding exponents decrease to \((\log 2)/2\). For small \(h>0\), choose a block with \(\log m/m\le h\le 2\log m/m\) and apply the inverse-dimension density witness in that block. [Earlier random-image construction](RANDOM-SUMSET-OBSTRUCTIONS.md) · [Selection of the block](exponential-density-rate/Green51DensityBlockSelection.lean) · [Moving-density witness](DENSITY-RADIUS-OBSTRUCTION.md) · [Green's original question](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.51)

A separate enumeration computed the finite extrema from all 65,814 subsets in dimensions zero through four. It checked the product inequality for all 484 pairs of subsets of two cubes of dimensions at most two, and all 100 corresponding density-threshold pairs. For nonempty factors the two maximal affine dimensions added exactly in every enumerated product.

Independent qualification checked 237 notebook source hashes and 240 kernel objects. There were 220 prior dependency-closed receipts and 20 fresh checks, including both pinned host modules and the literal comparison. The 15 new modules matched independently compiled objects byte for byte. All 53 new declarations and 825 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51ExponentialSumsetRate
~~~
