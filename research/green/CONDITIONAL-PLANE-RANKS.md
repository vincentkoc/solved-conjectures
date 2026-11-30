# Hyperplane probability given the number of missing directions

Choose each point of \(\mathbb F_2^d\) independently with probability \(p_d\) and call the sample \(A\). Let \(D\) be the set of nonzero vectors outside \(A+A\). Fix an integer \(b\ge0\). Choose \(p_d\) so that \(\mathbb E|D|=d+b+1\) for all sufficiently large \(d\). Such probabilities exist, and the conditioning event below has positive probability for all sufficiently large \(d\). Then
\[
 \lim_{d\to\infty}\Pr\bigl(A+A\text{ contains an affine hyperplane}\mid |D|=d+b+1\bigr)
 =1-\prod_{j=b+1}^{\infty}(1-2^{-j}).
\]
When \(|D|\le d\), containment holds deterministically. The displayed limit at \(d+b+1\) is strictly between zero and one, and lies between \(2^{-b-1}\) and \(2^{-b}\). The physical event uses the largest affine coset dimension from the pinned source. [Conditional probability](conditional-plane-ranks/Green51ConditionalPlaneRanks.lean) · [Dimension event](conditional-plane-ranks/Green51PhysicalRankEvent.lean) · [Bounds for the product](conditional-plane-ranks/Green51BinaryRankLimitBounds.lean)

The proof gives a uniform conditional law. Let \(2\le k_d\le C d^r\) eventually, and choose \(p_d\) with \(\mathbb E|D|=k_d\). Given \(|D|=k_d\), the law of \(D\) approaches the uniform law on the \(k_d\)-subsets of the \(2^d-1\) nonzero vectors in total variation. The comparison holds for every event on the labelled set, including events chosen separately in each dimension. Independent Bernoulli marks with integer mean \(k_d\) have their largest binomial mass at \(k_d\), where the mass is at least \(1/(4k_d)\). This lower bound lets the unconditional error survive division by the probability of the observed count. [Conditioned level law](conditional-plane-ranks/Green51PolynomialConditionedLevels.lean) · [Finite error](conditional-plane-ranks/Green51CalibratedOmissionSlices.lean) · [Unconditional omission law](GROWING-OMISSION-LAW.md)

For \(k=d+b+1\) independent uniform points, subtract the first point from every other point. The \(k-1\) differences form a uniform binary matrix, and the points lie in no affine hyperplane exactly when its rank is \(d\). The full-rank probability is \(\prod_{j=b+1}^{b+d}(1-2^{-j})\). Discarding tuples with a zero or a repeated point changes any event probability by at most \(k^2/2^d\). This proves the limit for the observed missing directions. Fulman and Goldstein give the classical finite and limiting rank laws for rectangular random matrices over finite fields. [Matrix counting](conditional-plane-ranks/Green51BinaryTupleCoordinates.lean) · [Comparison with sampling without replacement](conditional-plane-ranks/Green51UniformOrderingComparison.lean) · [Fulman and Goldstein](https://doi.org/10.1214/13-AOP889)

The earlier threshold theorem locates the transition when the number of missing directions is unobserved. The result here conditions on an exact count at its mean. Green 51 asks for an extremal dimension guarantee. [Hyperplane threshold](OMISSION-HYPERPLANE-WINDOW.md) · [Pinned Green 51](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/51.lean)

Exact finite checks covered 65,808 physical samples and 65,808 direction sets in dimensions two through four, 36,928 ordered samples for the rank product, and 1,711 binomial modes. The physical count event can be empty in small dimensions. The positivity conclusion is eventual.

Independent qualification checked 364 notebook source hashes and 367 kernel objects. There were 347 prior dependency-closed receipts and 20 fresh checks, including both pinned host modules and the literal comparison. The 17 new modules matched independently compiled objects byte for byte. All 46 new declarations and 1269 distinct axiom reports used only the standard axioms.

## Replay

From the pinned Formal Conjectures checkout, set `NOTEBOOK` to this repository and run

~~~sh
lake env python3 "$NOTEBOOK/scripts/replay-research" Green51ConditionalPlaneRanks
~~~
