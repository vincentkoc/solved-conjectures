# Gaussian padding of a strict Fisher-convexity witness

Let $f$ be a smooth, strictly positive probability density on $\mathbb R^d$ with finite Fisher information, in the precise sense of the pinned `IsWeaklyAdmissible`. Write $F(t)=I(f*\gamma_t)$ for its Fisher information under the original heat flow. Fix $x,y>0$ and nonnegative $a,b$ with $a+b=1$. If
$$
\Delta=F(ax+by)-aF(x)-bF(y)>0,
$$
then the same times and weights witness strict failure of ordinary convexity in $d+k$ dimensions after taking the product with $k$ independent Gaussian coordinates of variance $v>0$, provided
$$
v^3\Delta>k a b(x-y)^2.
$$
The resulting density is weakly admissible. For a fixed strict witness, variance of order $k^{1/3}$ suffices. The declarations are `GaussianPadding.original_witness` and `all_larger_dimensions` inside `Arxiv.«2605.18081»`. [Physical dimension transfer](FisherPropagatedWitness.lean)

Kenta Kitamura constructed an ordinary-convexity counterexample in dimension 41. Applying the transfer to that published witness gives a counterexample in every dimension $n\ge41$. The local proof establishes the transfer for every starting density and proves, by direct type comparison, that the pinned smooth refutation is equivalent to counterexamples in every sufficiently large dimension. The dimension-41 input comes from Kitamura’s separate proof. The smallest failing dimension remains undetermined here. Zou, Fan, Gao and Wang had used tensorization to treat **log-convexity** starting from a two-dimensional example. [Kitamura’s formal comparison](https://github.com/KitaKen1/fisher-information-nonconvexity/blob/fe6ade9846c53e5cb0dcbc00eca359c83f8d0f55/lean/Fisher41/FC/Main.lean) · [Zou, Fan, Gao and Wang](https://arxiv.org/abs/2605.18081) · [Pinned source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2605.18081/FisherInformationConvexity.lean)

The product identity for the original heat kernel uses a volume-preserving Euclidean splitting. The squared norm of the derivative of the product log-density splits into the two squared norms, so Fisher information adds for smooth positive probability densities with integrable energies. One Gaussian contributes $1/(v+t)$. Positivity, mass preservation and differentiability of the evolved input follow from the heat integral. [Product heat flow](FisherEuclideanHeatTensor.lean) · [Product Fisher information](FisherProductInformation.lean) · [Gaussian coordinate](FisherGaussianCoordinate.lean) · [Heat-flow regularity](FisherHeatRegularity.lean)

The padded score at any positive time is at most $F(t)+k/(v+t)$ and equality holds whenever $F(t)>0$. This formulation accommodates Lean’s total Bochner integral. A strict witness forces $F(ax+by)>0$. Adding the reciprocal profile to all three scores reduces the Jensen gap by exactly
$$
\frac{k a b(x-y)^2}{(v+x)(v+y)(v+ax+by)}.
$$
The endpoints’ upper estimates and the center equality give the stated sufficient bound. [Finite padding](FisherPhysicalPadding.lean) · [Exact reciprocal-profile gap](FisherGaussianJensenGap.lean)

From the pinned Formal Conjectures Lake environment, with `runner` the path to this notebook’s `scripts/replay-research`, run

```sh
lake env python3 "$runner" FisherPropagatedWitness
```

The independent replay rebuilt the pinned module and nine proof modules. All 21 exact-name axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.
