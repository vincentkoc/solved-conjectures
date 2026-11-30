# A moment bound for quantitative Boyd–Lawton specialization

Let $P$ be a complex polynomial in $n$ variables. Let $D$ bound the absolute coordinate differences between every two exponent vectors in its support. Suppose $0<a\le |P(z)|^2\le b$ for every $z$ on the unit torus, and write $\rho=(b-a)/(b+a)$. If the integer direction $r$ has no nonzero orthogonal integer relation of size at most $kD$ in the maximum norm, then
$$
|m(P(t^{r_1},\ldots,t^{r_n}))-m(P)|\le\frac{\rho^{k+1}}{1-\rho}.
$$
Both sides use the original integrals on the unit interval and unit cube. The bound is invariant under a common translation of the support exponents. The total degree of $P$ is always an admissible $D$. Compactness supplies $a,b$ for every $P$ that has no zero on the unit torus. The declarations are `MultivariableMahlerMeasure.Quantitative.original_log_gap`, `nonvanishing_exponential` and `original_nonvanishing_limit`. [Explicit bound](LawtonPhysicalGap.lean) · [Nonvanishing corollaries](LawtonNonvanishingRate.lean)

The characters in $|P|^2$ have frequencies $u-v$ for exponents $u,v$ in the support. Expanding products shows that the $j$th power of $1-2|P|^2/(a+b)$ has frequencies of size at most $jD$. For $j\le k$ every such character has the same integral on the cube and on the specialized line. This matches the first $k$ centered moments exactly. A degree-$k$ Taylor approximation to the real logarithm then bounds the difference of the two means. The factor of two for the two approximation errors cancels when passing from $\log |P|^2$ to $\log |P|$. [Support differences](LawtonPolynomialFrequencies.lean) · [Finite character sums](LawtonFiniteBands.lean) · [Matched moment estimate](LawtonMatchedLogMoments.lean)

Lawton proved convergence for every nonzero polynomial. The qualitative pinned theorem already has an OMA proof. Brunault, Guilloux, Mehrabdollahei and Pengo proved explicit exponential convergence for Laurent polynomials without unit-torus zeros in §4 of *Limits of Mahler measures in multiple variables*. This notebook gives a moment-based bound for the pinned one-dimensional specialization under that nonvanishing hypothesis. The comparison `source_limit_type` identifies the qualitative declaration by reflexivity. [Lawton](https://doi.org/10.1016/0022-314X(83)90063-X) · [Quantitative theorem](https://arxiv.org/abs/2203.12259) · [OMA formalization](https://github.com/lefttosolve2/open-math-agents/pull/3045) · [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/MultivariableMahlerMeasure.lean)

From the pinned Formal Conjectures Lake environment, with `runner` the path to this notebook’s `scripts/replay-research`, run

```sh
lake env python3 "$runner" LawtonNonvanishingRate
```

Independent replay rebuilt the pinned module and seven proof modules. All twelve named axiom reports use only `propext`, `Classical.choice` and `Quot.sound`.
