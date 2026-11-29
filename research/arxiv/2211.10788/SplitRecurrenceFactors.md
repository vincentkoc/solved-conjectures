# Split recurrence factors on the upper Hosoya diagonal

Let $U_n=2F_n+F_{n+2}$, let $r\ge0$ and $d\ge1$, and suppose two integer sequences satisfy $f_ng_n=U_{r+dn}$ for every $n\ge0$. The following conditions are equivalent.

1. Each factor satisfies a homogeneous linear recurrence with rational constant coefficients whose characteristic polynomial splits over $K=\mathbb Q(\sqrt5)$. The orders are arbitrary and may differ. Zero roots and repeated roots are allowed.
2. On each parity of $n$, one of the factors is eventually constant. The choice of factor and the constant may depend on the parity.

The converse gives a **common recurrence** for the two factors. If constancy holds on both parities from index $2N$ onward, its characteristic polynomial is $X^{2N}(X^2-1)(X^4-TX^2+D)$, with $T$ and $D$ the quadratic trace and norm of $\phi^{2d}$ and $\phi=(1+\sqrt5)/2$. Thus the six nonzero tail roots are $\pm1$, $\pm\phi^d$ and $\pm\bar\phi^d$. [Equivalence](HosoyaSplitFactorCriterion.lean) · [Common recurrence](HosoyaParityTailRecurrence.lean) · [Factorization over the quadratic field](HosoyaParityPolynomial.lean)

For example, take $f_n=U_n$ on even indices and $f_n=1$ on odd indices, and interchange the choices for $g_n$. Both factors are unbounded. Both satisfy the recurrence with polynomial $(X^2-1)(X^4-3X^2+1)$. This example explains why the choice of factor belongs inside the parity quantifier. The earlier classification of two binary recurrences allows arbitrary characteristic roots and gives a single signed geometric factor from index zero. The present criterion allows arbitrarily high order under a common splitting-field assumption. [Binary-factor classification](BinaryRecurrenceFactors.md)

## Why one factor becomes constant

On a tail, a solution of a split recurrence is a finite sum of terms $a^nP_a(n)$ over the splitting field. The proof decomposes the kernel of the characteristic polynomial in the shift operator into the kernels for its distinct primary factors. Newton interpolation recovers the polynomial coefficient for a nonzero root. A zero root contributes only an initial transient. Passing to either parity squares the nonzero frequencies, so they are positive at the real embedding. [Primary decomposition](HosoyaSplitRecurrences.lean) · [Newton interpolation](HosoyaNewtonComponents.lean) · [Parity sampling](HosoyaParitySpectra.lean)

The upper sequence has two Binet frequencies and two nonzero amplitudes $A,B$ on every positive-stride progression. At the place of $K$ above 11 where $\phi$ reduces to 4, $-A/B$ has valuation $-1$. If $h$ is an irreducible factor of $X^m+A/B$, the norm of a root of $h$ gives an $m$-th power equal to $(-A/B)^{\deg h}$. The valuation forces $m\mid\deg h$. Hence the binomial is irreducible for **every** $m>0$. Inverting the ratio handles the other ordering of the two frequencies. [Valuation](HosoyaElevenAdicRatio.lean) · [Norm and binomial argument](HosoyaAmplitudeBinomials.lean)

To apply this obstruction to factors with many frequencies, take logarithms of their positive real images. A rational linear functional separates the finite list of logarithms of the sites and their products. Clearing denominators and translating gives nonnegative integer exponents that preserve all needed product identities. Evaluate the polynomial coefficients at one field element avoiding their finitely many roots. The factorization now gives an ordinary polynomial binomial times a monomial. Irreducibility forces one projected factor to be a monomial. Injectivity on the original support gives one actual frequency in that factor. [Finite projection](HosoyaFrequencyProjection.lean) · [Coefficient encoding](HosoyaFrequencyEncoding.lean) · [Singleton support](HosoyaPositiveSpectra.lean)

Sending every frequency to 1 leaves the product of the amplitude polynomials equal to the nonzero constant $U_r$ at the start of the sampled progression. For a singleton support its amplitude must therefore be constant. An integer geometric divisor of an upper progression has ratio $1$ or $-1$ by the earlier Fibonacci return argument. Positivity of the sampled frequency selects $1$. Conversely, on each parity the constant sequence and the upper subsequence satisfy the displayed sixth-degree polynomial. Multiplication by a nonzero constant transfers its recurrence to the complementary factor. [Geometric factor](HosoyaSpectralGeometric.lean) · [Positive integer factor](HosoyaConstantSpectrum.lean) · [Forward classification](HosoyaSplitParityClassification.lean)

## Scope and replay

The pinned DeepMind declaration asks for infinitely many primes **equal to whole values** of $U_n$. Grantham and Granville discuss products of nonperiodic integer recurrences as an obstruction to prime values. The criterion here identifies all such split-recurrence factorizations on each progression, including the interlaced example. The prime-value question and the factorization classification for arbitrary nonsplit recurrences remain open here. A live search found the canonical formalization and the earlier binary-factor result. [Pinned predicate](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al.](https://arxiv.org/abs/2211.10788) · [Grantham–Granville, §2.3](https://arxiv.org/pdf/2307.07894#page=6) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Earlier notebook result](https://github.com/vincentkoc/solved-conjectures/pull/630)

From the notebook root, with Lean 4.33.1, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` and the pinned Formal Conjectures checkout, run

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaSplitFactorCriterion)
```

The endpoint is `Arxiv.«2211.10788».HosoyaRecurrenceProducts.split_factors_iff_parity_constants`. The independent replay covered 23 notebook modules. All 282 compiler-resolved transitive Formal Conjectures sources matched the pinned bytes. The 21 named audits in the 15 new modules report only `propext`, `Classical.choice` and `Quot.sound`. A separate integer calculation tested 3,200 factor pairs with strides up to 10, including parity switches, signed divisors and finite initial changes. It checked 172,800 instances of the tail recurrence. [Notebook replay environment](../../README.md#replay)

Codex assisted with the formalization.
