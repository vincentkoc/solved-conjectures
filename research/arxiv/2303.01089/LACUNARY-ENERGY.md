# Fourier energy of a multiplication-invariant circle measure

Let μ be a Borel probability measure on the unit circle, invariant under multiplication by an integer p ≥ 2. Write μ̂(k) for the integral of the positive-sign Fourier character, and E(N) for the sum of |μ̂(k)|² over −N ≤ k ≤ N. If m ≠ 0 and a = |μ̂(m)| > 0, then for every integer power b of p with b ≥ 3 and every N ≥ |m|,

```
E(N) ≥ (N / (|m| b)) ^ (2 a² / (9 log b)).
```

In particular, μ is normalized Haar measure if and only if for every ε > 0 there are arbitrarily large N with E(N) < N^ε. A non-Haar measure satisfies a positive power lower bound at every sufficiently large cutoff, including cutoffs between consecutive powers of b. Haar measure has E(N) = 1.

## Relation to Conjecture 1.3

The pinned declaration requires two multiplicatively independent integers p, q ≥ 2, the source's own atomlessness class, a probability measure and both measure-preserving maps. The Lean statement `source_iff_thin` identifies this conjecture exactly with the assertion that all these measures satisfy the Fourier-energy criterion above. The outstanding implication is from atomlessness and the two invariances to the existence of the small-energy cutoffs. The power lower bound and the equivalence for a single invariant measure use only the p-invariance and probability hypotheses. [Pinned DeepMind declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2303.01089/FurstenbergTimesPTimesQ.lean) · [Badea and Grivaux](https://arxiv.org/abs/2303.01089)

## The estimate

Fix a phase z of modulus one such that Re(z μ̂(m)) = a. All the modes m bⁱ have the same coefficient. For t = 2a/9, form the product of the L factors 1 + t Re(z exp(2π i m bⁱ x)), starting at i = 0. The bound log(1+u) ≥ u − 2u² for u ≥ −1/2 and the tangent-line inequality for the exponential give a product integral at least exp(L(ta−2t²)).

The frequency sums indexed by L balanced base-b digits are distinct and lie in [−|m|bᴸ, |m|bᴸ]. The squared Fourier amplitudes of the product sum to (1+t²/2)ᴸ. Cauchy–Schwarz therefore bounds its squared integral above by this factor times E(|m|bᴸ). Dividing and using log(1+t²/2) ≤ t²/2 gives E(|m|bᴸ) ≥ exp(2a²L/9). Monotonicity gives the displayed all-cutoff bound. Fourier uniqueness recovers normalized Haar from the vanishing of every nonzero coefficient. Riesz products and dissociated frequencies are classical tools for large spectra. [James R. Lee, *Covering the large spectrum and generalized Riesz products*](https://arxiv.org/abs/1508.07109)

The point mass at zero is a boundary check for the single-map statement. It has a = 1 and E(N) = 2N+1. Haar has all nonzero coefficients zero, so the nonzero-mode hypothesis never applies.

## Lean verification and overlap

The three companion modules contain the Riesz product, the physical energy estimate and the original source comparison. The comparison file type-checks the original declaration against its exact higher-order proposition. An independent Lean 4.33.1 build and kernel replay checked those three modules and the canonical source. All 32 named proof reports used only `propext`, `Classical.choice` and `Quot.sound`.

DeepMind's issue tracks the source statement. The earlier Open Math Agents reduction treats absolute continuity. The Left to Solve index listed the different Conjecture 1.4. This notebook records an explicit Fourier-energy reduction and its formal proof, with no priority claim for the underlying large-spectrum method. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/3835) · [Earlier reduction](https://github.com/lefttosolve2/open-math-agents/pull/21276) · [Left to Solve](https://lefttosolve.com/p/Arxiv.id2303_01089.conjecture_1_3)
