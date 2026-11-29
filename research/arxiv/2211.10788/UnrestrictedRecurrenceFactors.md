# Rational recurrence factors on every upper Hosoya progression

Let $U_n=2F_n+F_{n+2}$, where $F_n$ is the Fibonacci sequence. Fix $r\ge0$ and $d\ge1$, and suppose two integer sequences satisfy $f_ng_n=U_{r+dn}$ for every $n\ge0$. Then the following are equivalent.

1. Both sequences satisfy homogeneous linear recurrences of finite order with rational constant coefficients.
2. There are a positive period $T$ and a cutoff $N$ such that, for each $j<T$, either $f_{T(N+n)+j}$ or $g_{T(N+n)+j}$ is constant for all $n\ge0$.

The choice of factor and its constant may depend on $j$. There is no restriction on the characteristic roots, their multiplicities or the finite initial values. The two factors can be given a **single** recurrence. Write $\tau$ and $\nu$ for the quadratic trace and norm of $\phi^{2dT}$, where $\phi=(1+\sqrt5)/2$. A characteristic polynomial for that recurrence is

$$
X^{TN}(X^{2T}-1)(X^{4T}-\tau X^{2T}+\nu).
$$

[Lean equivalence and common recurrence](HosoyaUnrestrictedFactorCriterion.lean) · [Forward classification](HosoyaArbitraryFactorClasses.lean) · [Earlier split-field result](https://github.com/vincentkoc/solved-conjectures/pull/638)

A period of two alone would give a false conclusion. Take $f_n=U_n$, $g_n=1$ on multiples of three, and interchange the two factors elsewhere. Each factor is unbounded on each parity, and both satisfy rational recurrences by the converse with $T=3$. This also explains why the theorem permits two globally nonperiodic factors. Grantham and Granville discuss Ritt factorization and interlacing as potential obstructions to prime values. The classification applies to this specific upper sequence on every positive-stride progression. Infinitude of primes equal to whole values of $U_n$ remains open. [Grantham–Granville, §§2.3–2.5](https://arxiv.org/pdf/2307.07894#page=6) · [Ching et al.](https://arxiv.org/abs/2211.10788) · [Pinned prime-value predicate](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

## Reducing to the quadratic field

Over the complex numbers each rational recurrence has a tail representation $\sum_a P_a(n)a^n$. Its termwise product with the other factor equals a sum with two nonzero frequencies from Binet’s formula. Uniqueness gives this identity in the algebra of finite sums indexed by frequencies, whose coefficients are polynomials. For each $n$, substitute $a^n$ for every frequency while keeping the polynomial variable free. The resulting two polynomials multiply to the nonzero number $U_{r+dn}$. Both polynomials are constant. Uniqueness recovers constancy of every individual nonzero-frequency amplitude. [Polynomial amplitudes](HosoyaNonsplitAmplitudes.lean) · [Tail representations](HosoyaSplitRecurrences.lean) · [Sampling](HosoyaProgressionSpectra.lean)

The complex logarithm is additive on products modulo rational multiples of $2\pi i$. Two nonzero frequencies have the same logarithm class exactly when some common positive power makes them equal. One sampling step resolves all such coincidences in any given finite set. Project this rational vector space further modulo the line spanned by the difference of the two Binet logarithms. Integer weights can distinguish unequal projected classes by more than any separation within a single class, while preserving addition on the finite set of relevant products. [Logarithm classes](HosoyaComplexFrequencyClasses.lean) · [Separating weights](HosoyaTransverseWeights.lean) · [Polynomial exponents](HosoyaTransverseExponents.lean)

For a nonzero univariate polynomial, its largest exponent minus its smallest exponent is additive under multiplication. The encoded Binet binomial has both frequencies in the same projected class. A factor containing two frequencies from different projected classes would be wider than the product. Consequently each factor occupies a single projected class. A further common power therefore puts all ratios of frequencies within that factor into $K=\mathbb Q(\sqrt5)$. The finite set and sampling step work for all offsets, even when sampling cancels some frequencies. [Polynomial widths](HosoyaBinomialSupportWidth.lean) · [Confinement](HosoyaTransverseConfinement.lean) · [Uniform power](HosoyaSubfieldSampling.lean) · [Common sampled set](HosoyaCommonBinomialSampling.lean)

For a sum $h_n=\sum_{i=1}^k c_i a_i^n$ with distinct frequencies and nonzero amplitudes, the Hankel matrix $(h_{n+i+j})_{0\le i,j<k}$ factors through a Vandermonde matrix and a diagonal matrix. Its determinant at $n=0$ is nonzero. The ratio of its determinants at $n=1$ and $n=0$ is $\prod_i a_i$, which belongs to the field of values. Since the within-factor ratios lie in $K$, multiplying this product by $\prod_j(a_i/a_j)$ gives $a_i^k\in K$. A factorial covers all possible support sizes, and solving a Vandermonde system over $K$ recovers the sampled amplitudes there as well. The split-field classification then applies separately on each sampled progression. [Hankel determinant](HosoyaHankelFrequencyProduct.lean) · [Frequency and amplitude descent](HosoyaFrequencyDescent.lean) · [Sampled spectrum](HosoyaSampledSpectrumDescent.lean) · [Binomial factors](HosoyaBinomialFactorDescent.lean) · [Common stride](HosoyaBinomialSpectralStride.lean) · [Hosoya specialization](HosoyaArbitraryRecurrenceStride.lean)

For the converse, restrict to a single class modulo $T$. A constant factor and its complementary factor both satisfy the common tail recurrence there, because the constant is nonzero and the product satisfies Binet’s recurrence. Substituting $X^T$ into the common shift polynomial interlaces the classes. The initial factor $X^{TN}$ accommodates the transient. [Converse](HosoyaUnrestrictedFactorCriterion.lean)

## Replay and scope checks

The live DeepMind source matched the notebook pin. Issue and PR searches recovered the canonical statement, the earlier binary-factor classification and the split-field criterion. The Open Math Agents Lucas result concerns a different determinant, and the Left to Solve search found no matching Hosoya factorization record. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Binary-factor result](https://github.com/vincentkoc/solved-conjectures/pull/630) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/issues/27069) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

From the notebook root, use the pinned Lean 4.33.1 environment and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaUnrestrictedFactorCriterion)
```

The endpoint is `Arxiv.«2211.10788».HosoyaRecurrenceProducts.rational_factors_iff_residue_constants`. An independent integer calculation checked 403,200 instances of the tail recurrence across 2,240 factor pairs with periods 1 through 14 and strides up to 16. The sample included nonunit constant factors, class switches and arbitrary factorizations during the transient. In 33,412 instances before the cutoff the tail identity failed. [Notebook replay environment](../../README.md#replay)

Lean 4.33.1 rebuilt all 40 notebook modules in a clean output directory and independently kernel-replayed each one. All 22 named audits in the 17 new modules reported only `propext`, `Classical.choice` and `Quot.sound`. All 282 transitive Formal Conjectures sources matched the pin.

Codex assisted with the formalization.
