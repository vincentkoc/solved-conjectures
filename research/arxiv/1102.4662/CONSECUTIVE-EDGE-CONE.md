# A cone of independent Atiyah–Sutcliffe point polynomials

Let $x_0,\ldots,x_m$ be an ordered configuration in three-space. Suppose every consecutive edge has positive vertical increase and horizontal length at most $s$ times that increase. If $s\ge0$ and $(1+s/2)^m<2$, the original $m+1$ homogeneous binary point polynomials are linearly independent over $\mathbb C$. The simpler bound $ms<2\log 2$ also suffices. The criterion allows different vertical gaps, arbitrary horizontal azimuths and noncoplanar configurations. [Consecutive-edge theorems](AtiyahAdjacentCone.lean) · [Canonical target and definitions](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1102.4662/AtiyahSutcliffe.lean)

The triangle inequality extends the edge slope bound to every forward chord. In the canonical direction lift, the horizontal norm $h$, vertical displacement $z$ and Euclidean length $r$ satisfy $h^2=(r-z)(r+z)$. Choosing the larger chart coordinate as scale bounds the other normalized coordinate by $h/(r+|z|)\le s/2$. The north pole is included using the lift’s designated value $(1,0)$. [Chart estimates](AtiyahConeDirectionCharts.lean)

After substituting $(1,X)$ and removing one nonzero scalar per row, the polynomial for vertex $i$ is a perturbation of $X^i$. Its sum of absolute coefficient errors in degrees $0,\ldots,m$ is at most $(1+s/2)^m-1$. A dependence with coefficients $c_i$ would force $\sum_i|c_i|$ to be bounded by a strictly smaller multiple of itself. Independence of the substituted polynomials implies independence of the original homogeneous polynomials. [Coefficient estimate](AtiyahConeProductBound.lean) · [Independence criterion](AtiyahConeCoefficientMass.lean) · [Transfer to the original polynomials](AtiyahPhysicalCone.lean)

This is a sufficient geometric condition. Eickhoff constructed a singular 69-point configuration. The literature on “almost collinear” configurations includes the family with all but one point exactly collinear. The bound here permits all points to move and quantifies the allowed slope in terms of their number. [Eickhoff’s counterexample](https://arxiv.org/abs/2610.33090) · [Mazur and Petrenko](https://arxiv.org/abs/1102.4662) · [Svrtan and Urbiha](https://arxiv.org/abs/math/0609174)

From the pinned Formal Conjectures Lake environment, with `runner` the path to this notebook’s `scripts/replay-research`, run

```sh
lake env python3 "$runner" AtiyahAdjacentCone
```

The independent replay rebuilt the canonical module and five proof modules. All ten exact-name reports use only `propext`, `Classical.choice` and `Quot.sound`. The type check `AtiyahSutcliffe.Cone.source_target` compares the pinned conjecture by reflexivity.
