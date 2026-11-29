# A vanishing overlap fraction for five-point Steiner systems

Let \(d\ge3,\ q=4^d,\ v=q^3+1\). There are at least \(2^{dq^3}\) ordinary \(S(3,5,v)\) on the same \(v\) points such that, for every two different members and **every** permutation of the points, their common-block fraction is strictly less than
\[
 \theta_d=\left(1+8\sqrt{d/q}\right)\frac{2}{(q-2)(q-3)}.
\]
Here \(q^2\theta_d\to2\), so the permitted fraction is asymptotic to \(2v^{-2/3}\). In particular the members are pairwise nonisomorphic. Each has \(\binom v3/10\) blocks in the pinned host's ordinary block-design predicate. The host asks for eventual existence for every admissible order at every fixed strength and block size. This construction supplies a specified infinite sequence of orders for strength three and block size five. [Packing theorem](Erdos722CubicTowerPacking.lean) · [Limits](Erdos722CubicPackingLimits.lean) · [Canonical statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/ErdosProblems/722.lean)

For \(d=3\), this gives at least \(2^{786432}\) designs on 262,145 points. Each has 300,239,975,153,664 blocks. No pair can share more than 433,776,238,277 blocks under any point relabelling, less than 0.145 percent. [Finite specialization](Erdos722FirstCubicPacking.lean)

## Why the local order grows

Use Witt's subline systems from the field tower \(\mathbb F_4\subseteq\mathbb F_q\subseteq\mathbb F_{q^3}\). The carriers form an \(S(3,q+1,v)\). Independently relabel a copy of \(S(3,5,q+1)\) inside each carrier. Each triple of points is covered exactly once at both levels. The number of carriers is \(J=q^6+q^4+q^2\). The proportion of local five-subsets occupied by blocks is
\[
  \rho_q=\binom{q-2}{2}^{-1}=\frac{2}{(q-2)(q-3)}.
\]
The cutoff in the earlier fixed-parameter bound depends on the local order and on the distance from its threshold. The cubic tower requires quantitative control as both change. [Subline inputs](Erdos722SublineRefinementModels.lean) · [Exact parameters](Erdos722CubicSublineParameters.lean) · [Fixed-parameter estimate](SteinerRefinementOverlap.md)

For \(0\le x\le1\), the exponential moment at \(s=\log(1+x)\) gives a rate at least \(\rho_q x^2/2\) per carrier for common-block fraction \((1+2x)\rho_q\). This follows from \(\log(1+x)\ge x/(1+x)\) and \(\log(1+x\rho_q)\le x\rho_q\). The maximal packing bound pays for all \(v!\) point permutations. More generally, for any cubic-order carrier and local designs of these parameters with \(q\ge6\), one can retain at least
\[
  \exp\bigl(x^2q^4-\log(v!)\bigr)
\]
members. For the explicit tower choose \(x=4\sqrt{d/q}\). The packing exponent is at least \(16dq^3\), while \(v!\le 2^{(6d+1)v}\). These bounds already give the stated count at \(d=3\). [Moving rate](Erdos722MovingOverlapRate.lean) · [Tradeoff](Erdos722CubicPackingTradeoff.lean) · [Permutation budget](Erdos722CubicPackingBudget.lean)

At the critical fraction \(\rho_q\), a family in a **fixed** carrier pool with pairwise intersection at most this fraction has at most \(2(q^6+q^4+q^2)(q+1)^5\) members. This upper bound uses only the identity labelling. It allows all ordinary Steiner systems whose blocks lie inside the carriers, even when different local isomorphism types occur. The argument punctures a constant-weight family on the pool of candidate blocks. [Support theorem](Erdos722CarrierSupportedOverlap.lean) · [Polynomial ceiling](Erdos722CubicCriticalCeiling.lean)

## Attribution and verification

Witt's spherical geometries supply the designs. The tail bound and maximal-packing step use the earlier notebook proof based on exponential moments and Gilbert packing. The additional estimate controls both the moving density and the decreasing relative excess, after paying for all point permutations. The critical bound applies to systems supported on a common carrier pool. Historical priority for these quantitative bounds is unestablished. [Witt subline construction](../Erdos722ProjectiveSublines.lean) · [Spherical geometries](https://doi.org/10.1007/s10623-026-01888-w) · [Gilbert](https://doi.org/10.1002/j.1538-7305.1952.tb01393.x) · [Earlier overlap proof](SteinerRefinementOverlap.md) · [Classical finite intersection spectra](https://doi.org/10.1016/0097-3165%2874%2990054-5)

As a separate finite check, the polynomial \(X^{18}+X^5+X^2+X+1\) gives a primitive binary field representation. Enumerating the projective images of the four-element subfield inside the 64-element subfield produced all 4,368 local blocks. Their 43,680 triples were each covered exactly once. For 24 sampled outer carriers, 192 additional triples reconstructed their original 65-point carriers. The formal construction covers the entire outer point set.

The DeepMind host PR, large-system formalization, small-parameter automorphism issue, Left to Solve index and Open Math Agents reductions were checked on 29 November 2026. Their statements concern the host, other parameters or existence reductions. [Host PR](https://github.com/google-deepmind/formal-conjectures/pull/5495) · [Large Steiner systems](https://github.com/google-deepmind/formal-conjectures/pull/3524) · [Automorphism issue](https://github.com/google-deepmind/formal-conjectures/issues/3700) · [Left to Solve](https://lefttosolve.com/api/solved) · [Open Math Agents reduction](https://github.com/lefttosolve2/open-math-agents/pull/17505)

The independent Lean replay rebuilt and kernel-checked 31 notebook modules. The ten new compiled modules matched the development build byte for byte. A separate build replayed the four pinned host modules. Eight type-checked examples compare the quantified statements with the host predicate and test the limits and finite specialization. The 25 new declarations and five imported declarations audited use only standard Lean axioms. The host conjecture itself retains its existing placeholder.

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to the notebook checkout and run the following.

```sh
lake env python3 "$NOTEBOOK/scripts/replay-research" \
  Erdos722CubicPackingLimits Erdos722CubicPackingTradeoff \
  Erdos722CubicCriticalCeiling Erdos722FirstCubicPacking
```
