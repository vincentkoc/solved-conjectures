# Prime divisors of prime-index Lucas–Fibonacci terms

Let \(U_n=F_n+L_{n+1}=2F_n+F_{n+2}\), and count each prime \(p\le X\) once if \(p\mid U_q\) for some prime \(q\). Write \(D(X)\) for that count divided by \(\pi(X)\), the number of all primes through \(X\). Define
\[
P=\prod_{\ell\ {\rm odd\ prime}}\left(1-\frac{2\ell}{\ell^3-1}\right),
\qquad \delta=\frac{75965}{173964}P .
\]

Unconditionally, for every \(c>\delta\), \(D(X)<c\) for all sufficiently large \(X\). In particular the proportion is eventually below \(28\%\). Under the two conductor estimates below, \(D(X)\to\delta\). Exact rational comparisons give \(27/100<\delta<7/25\). [Density and upper bound](HosoyaPrimeIndexGlobalDensity.lean.in) · [Rational enclosure](HosoyaGlobalOrderEnclosure.lean)

For \(p>11\), put \(N_p=p-(5/p)\). Divide \(N_p\) by the Fibonacci rank of apparition to obtain \(I_p\), and by the multiplicative order of the trace-\(27/11\) torus element to obtain \(J_p\). Assume that some \(C\ge0\) satisfies the following bound for both \(T=I\) and \(T=J\), for every sufficiently large \(X\) and every prime \(11<\ell\le\sqrt X/(\log X)^4\).
\[
 \#\{11<p\le X:p\text{ prime},\ \ell\mid T_p\}
 \le \frac{CX}{\ell(\ell-1)\log X}+C\sqrt X(\log X)^2 .
\]
The notebook proves the finite-level laws and the unconditional upper bound directly. DeepMind asks whether infinitely many primes equal some \(U_n\), allowing arbitrary \(n\). The infinitude of those prime values stays open. [Conductor hypotheses](HosoyaPairedConductorApproximation.lean.in) · [Pinned DeepMind declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Hosoya sequence in the original paper](https://arxiv.org/abs/2211.10788)

## The remaining quadratic class

The earlier calculation covers primes where \(5\) or \(-1\) is a nonsquare and contributes \(4829P/12426\). The complementary class, where both are squares, contributes \(8359P/173964\) under the same estimates. Each constant uses \(\pi(X)\) as its denominator. At \(p>11\) with an odd-index multiple, \(-11\) must also be a square. [Earlier strata](PrimeIndexStratifiedDensity.md) · [Finite quadratic tests](HosoyaSplitFiniteFrobenius.lean)

At levels divisible by \(220\), the Kummer action realizes every pair of even translations at slope one. When all three quadratic characters split, reduction of both labelled root sets to level two forces even offsets. Thus for each admissible slope the image consists of exactly those offsets. This accounts for a factor of four when summing over all affine motions. [Independent translations](HosoyaEvenLayerTranslations.lean) · [Parity of the two offsets](HosoyaSplitSlopeParity.lean) · [Image and average](HosoyaSplitMotionMean.lean)

Among dyadic motions with slope \(1\bmod 4\) and two even offsets, the proportion that pass all powers-of-two tests tends to \(3/7\). At the odd primes \(5,11\), the split characters change each ordinary factor \(1-2\ell/(\ell^3-1)\) to \(1-4\ell/(\ell^3-1)\). All other odd factors retain their ordinary values. Multiplying these corrections by the density \(1/8\) of the three simultaneous quadratic splitting conditions yields the complementary constant. [Dyadic recurrence](HosoyaDyadicAgreementMean.lean) · [Odd factors](HosoyaSplitFactorProduct.lean) · [Product limit](HosoyaSplitOrderConvergence.lean)

The Chinese remainder theorem gives the joint finite test. Bounded coindices are equal exactly when all their prime-power divisibility tests agree. The two estimates control the proportion outside the bounded range. The discrepancy between equal torus orders and prime-index divisibility has density zero. [Finite test](HosoyaSplitBankFrobenius.lean) · [Bounded comparison](HosoyaSplitOrderTransfer.lean.in) · [Density-zero discrepancy](HosoyaPrimeIndexDensityTransfer.lean.in) · [Perucca on simultaneous local order valuations](https://arxiv.org/abs/0909.4806)

An independent Dickson-recurrence calculation tested all 78,493 primes \(11<p\le10^6\). The two orders were equal at 21,819 primes, including 2,349 in the complementary class. Among the 9,702 primes splitting all three characters, 4,132 passed the dyadic test. Truncating \(P\) at \(10^6\) gives \(0.27843756\) for the full constant and \(0.03063858\) for the complementary constant. The rational enclosure above uses exact arithmetic and an infinite-tail bound.

## Replay

Follow the [quadratic-strata replay](PrimeIndexStratifiedDensity.md#replay) with the pinned analytic sources. Materialize the two additional templates as their adjacent Lean files in the replay snapshot, then pass `HosoyaPrimeIndexGlobalDensity` to the notebook runner from the pinned Formal Conjectures Lake environment.

Lean 4.33.1 independently rebuilt and kernel-replayed 374 notebook modules. The 283 recursively resolved Formal Conjectures sources matched the pinned revision. The 1,310 axiom reports covered all 85 named declarations. Eight reports were axiom-free. The others used only `propext`, `Classical.choice` and `Quot.sound`.

Codex assisted with the formalization.
