# Validity of a uniformly chosen residue set

Fix a prime \(p\) and choose an \(n\)-element subset of \(\mathbb Z/p\mathbb Z\) uniformly. Write \(f(n,p)\) for the probability that it satisfies Fonollosa's original \(\mathrm{IsValidMod}\). A set is valid when its sum has a unique representation by \(n\) terms drawn with repetition from the set, up to permutation. For \(9\le n\le p\), put \(B_n=\binom{2n-1}{n}\). Then
\[
 f(n,p)\le \frac{6p}{B_n},\qquad
 1-f(n,p)\le\frac{2(B_n-1)}p,\qquad
 \lim_{n\to\infty}\frac{B_n\sqrt n}{4^n}=\frac1{2\sqrt\pi}.
\]
Consequently, for any sequence of primes \(p_n\ge n\), validity tends to zero if \(p_n\sqrt n/4^n\to0\), and tends to one if \(p_n\sqrt n/4^n\to\infty\). The theorem leaves open the limiting probability when this ratio tends to a finite positive constant. Small probability also allows exceptional valid sets. Determining the least modulus admitting such a set remains an extremal question. [Finite bounds](MinModulusAllPrimeSizes.lean) · [Binomial scale](MinModulusBinomialScale.lean) · [Limits for the original validity fraction](MinModulusRandomThreshold.lean)

## Counting repeated-sum witnesses

Label the set \(x_0,\ldots,x_{n-1}\). A different representation is an integer vector \(m\ge0\) with \(\sum_i m_i=n\), \(m\ne\mathbf1\), and \(\sum_i(m_i-1)x_i=0\). For \(p>n\) each of the \(B_n-1\) alternatives gives a hyperplane of size \(p^{n-1}\) among all labelled tuples. A union bound controls invalid sets. [Original predicate and indexed multiplicities](MinModulusIndexedProfiles.lean) · [Invalid-set count](MinModulusInvalidSetBound.lean)

For the other direction, keep just the \(M=\binom{2n-2}{n}\) alternatives with \(m_0=0\). Each predicts one forbidden anchor \(x_0\) from the other \(n-1\) labels. Distinct predictions agree on exactly a \(1/p\) fraction of tails because some coefficient of their difference is nonzero modulo \(p\), and solving for the corresponding tail entry is a bijection. Counting coincidences bounds the variance of the number of predictions at an anchor. In particular, at most \(p^{n+1}/M\) full tuples escape every prediction. [Profiles](MinModulusAnchorProfiles.lean) · [Exact collisions](MinModulusProfileCollisions.lean) · [Moments](MinModulusWitnessMoments.lean) · [Missed anchors](MinModulusUnhitCount.lean)

Each set has \(n!\) injective labellings. For \(p\ge n^2\), at least half of all tuples are injective, and \(B_n\le3M\). These facts give both displayed bounds for sampling without replacement. For \(n\ge9\) and \(p<n^2\), translating a valid set to contain zero would give \(2^{n-1}\) distinct subset sums while \(p<n^2\le2^{n-1}\). The asymptotic constant follows from \(2B_n=\binom{2n}{n}\) and the Wallis product. [Labellings](MinModulusSetLabellings.lean) · [Sampling bounds](MinModulusSamplingBounds.lean) · [Anchored subset sums](MinModulusAnchoredSubsetSums.lean)

## Scope and replay

Fonollosa studies the least modulus of a valid set. Inal proves the general lower bound \(2^{n-1}\), and Sun sharpens deterministic obstructions. The earlier notebook result gives a quantitative packing deficit when a pair has difference of additive order three. Here the estimates count all valid sets at each prime modulus. The notebook compares directly with the pinned upstream predicate and statement in the namespace `Arxiv.«2607.08366».RandomValidity`. [Pinned problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2607.08366/MinModulus.lean) · [Fonollosa](https://arxiv.org/abs/2607.08366) · [Inal](https://doi.org/10.17605/OSF.IO/C58Q9) · [Sun's development](https://github.com/google-deepmind/formal-conjectures/pull/8416) · [Order-three packing](https://github.com/vincentkoc/solved-conjectures/pull/984) · [OMA extremal reduction](https://github.com/lefttosolve2/open-math-agents/pull/17721) · [Left to Solve](https://lefttosolve.com/p/Arxiv.2607.08366.min_modulus)

The declarations `sampling_bounds_all`, `scale_asymptotic`, `below_transition` and `above_transition` give the finite estimates, scale and two limits. To replay, set `runner` to the notebook's `scripts/replay-research` and run `lake env python3 "$runner" MinModulusRandomThreshold` in the pinned Formal Conjectures checkout.

Lean 4.33.1 independently rebuilt and kernel-replayed 16 objects, including the pinned canonical module and both previously signed subset-sum modules. All 47 fully qualified axiom reports used only standard Lean axioms.
