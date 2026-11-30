# Green 51 at moving densities

Let \(d(n,\alpha)\) be the largest dimension of an affine subspace guaranteed in \(A+A\) for every \(A\subseteq\mathbb F_2^n\) of density at least \(\alpha\). There are absolute constants \(c>0\) and \(0<\alpha_0<1\) for which, in every sufficiently large dimension \(n\), **every** \(0<\alpha\le\alpha_0\) satisfies
\[
 n-d(n,\alpha)\ \ge\ c\sqrt n\,\min\{\log(1/\alpha),\log n\}.
\]
In particular one can take a set of density at least \(1/n\) whose sumset contains no affine subspace of codimension less than \(c\sqrt n\log n\). The statement uses the original extremum over all binary sets. The dimension cutoff is independent of \(\alpha\). [Uniform theorem](density-radius-obstruction/Green51MovingDensityObstruction.lean) · [Finite-set witness](density-radius-obstruction/Green51PolynomialDensityWitnesses.lean)

## Fixed densities

Write \(\Phi\) for the standard normal distribution function. For every integer \(K\ge1\), \(z>0\), \(\alpha<\Phi(-z)^K\) and \(0<\varepsilon\le1\), all sufficiently large \(n\) satisfy
\[
 n-d(n,\alpha)\ \ge\ (1-\varepsilon)Kz\sqrt n .
\]
Take the intersection of \(K\) complements of Hamming balls, each in an independently chosen basis. The frames can be chosen to exclude affine subspaces of the stated codimension for every centre tuple. Once the frames are fixed, averaging over independent centres gives density at least the \(K\)th power of the one-ball complement density. The central limit theorem gives its limit \(\Phi(-z)\) at radius \(\lfloor(n+z\sqrt n)/2\rfloor\). [Centre averaging](density-radius-obstruction/Green51MeanHammingCentres.lean) · [Gaussian limit](density-radius-obstruction/Green51NormalHammingTail.lean) · [Fixed-density inequality](density-radius-obstruction/Green51GaussianDensityObstruction.lean)

## Dependence on dimension

For the threshold \(z=1\), the finite bound on short linear relations applies to every \(1\le K\le\log n/2000\) in all sufficiently large dimensions. Put \(q=\min(1/2,\Phi(-1)/2)>0\). Averaging still supplies density at least \(q^K\) and the forbidden codimension is at least \(K\sqrt n/2\). Choosing \(K\) from the density and the dimension gives the minimum in the first display. The coefficient \(1/2000\) is a sufficient cutoff from this proof. [Finite obstruction](density-radius-obstruction/Green51FiniteRadiusDensityGap.lean) · [Logarithmic frame budget](density-radius-obstruction/Green51UniformFrameDensityGap.lean) · [Density budget](density-radius-obstruction/Green51TruncatedLogarithmicBudgets.lean)

Ruzsa's construction and Green's finite-field Hamming-ball example give the fixed-density square-root obstruction. Sanders states the Green–Ruzsa estimate for densities close to one half. Here multiple bases give the dependence on small densities for affine subspaces. The exact unrestricted function asked for in Green 51 remains open. [Green, Problem 51](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.51) · [Green, Theorem 9.4](https://arxiv.org/abs/math/0409420) · [Sanders, Theorem 1.3](https://doi.org/10.4064/aa146-1-6)

An independent dimension-three calculation enumerated 168 second frames and all eight relative centres at each radius \(0,1,2,3\). All 672 exact averages agreed with the squared one-ball fraction. The density-to-extremum comparison also held for all 2,016 eligible frame, radius and density choices against the extrema computed from all 256 subsets and 51 distinct nonempty affine subspaces.

Independent qualification checked 220 notebook source hashes and 223 kernel objects. There were 151 prior dependency-closed receipts and 72 fresh checks, including both pinned host modules and the literal comparison. The 15 new modules matched independently compiled objects byte for byte. All 34 new declarations and 764 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51PolynomialDensityWitnesses
~~~
