# Unconditional upper densities for divisors at two-square indices

For \(U_n=2F_n+F_{n+2}\), count a prime \(p\le X\) once if it divides some \(U_{a^2+b^2}\), with \(a,b\ge0\). On the lower diagonal count primes dividing \(2F_{m+2}+F_m\) at a physical index \(m+2=a^2+b^2\). Each count, divided separately by \(\pi(X)\), has upper limit at most
\[
\delta=\frac{1191415975}{2028120192}
 \prod_{q\ {\rm prime},\ q\ne 2,5,11}
 \left(1-\frac{q}{q^3-1}
       -{\bf1}_{q\equiv3\bmod4}\frac{(q-1)q^3}{(q^3-1)(q^4-1)}\right).
\]
Consequently, for all sufficiently large \(X\), each count is strictly below \(0.482\pi(X)\). These upper limits are unconditional. The earlier result identifies both limits with \(\delta\) under a uniform short-coindex estimate. Lower bounds for the actual counts and the upstream infinitude of prime values remain separate questions. [Upper relative densities](HosoyaOrientedUpperRelativeDensity.lean.in) · [Physical counts](HosoyaTwoSquareUnconditionalCeilings.lean.in) · [Euler product](SquareSumPrimeEulerProduct.md) · [Pinned prime-value predicate](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

## Proof

For an actual divisor at a two-square index, no finite odd-prime test can detect a failure of unrestricted divisibility or an incompatible odd valuation. A finite dyadic test sometimes assigns a surviving prime half weight. When the target coindex has dyadic valuation \(j\), a genuine index supplies a full projective fibre above a signed sum of two squares modulo \(2^{j+2}\). Reflection negates the target translation, preserves root counts, and interchanges the two signs. [Index witnesses](HosoyaRepresentedOffsetFull.lean.in) · [Single-diagonal majorant](HosoyaOrientedPrimeCover.lean.in) · [Reflection](HosoyaOrientedMotionReflection.lean.in)

The signs cannot both pass at that stage. If \(2^{k+1}\mid x(a^2+b^2+c^2+d^2)\), then \(2^k\mid x(a^2+b^2)\). The unscaled proof uses the fact that four squares summing to zero modulo eight have four even roots, followed by descent. The scaled version removes factors of two from \(x\). Applied to opposite full fibres, it forces the target translation to vanish modulo \(2^{j+1}\), contradicting the detected valuation. [Four squares](HosoyaFourSquaresDyadicSeparation.lean) · [Scaled divisibility](HosoyaScaledFourSquares.lean) · [Fibre separation](HosoyaOrientedDyadicReadout.lean.in)

On each finite Galois image the two directed tests have equal means and their sum is at most twice the original test weight. Finite-conductor prime averages give a separate upper bound for each diagonal. Choosing sufficient conductor width and depth for a given error, and then taking \(X\) large, proves the unconditional ceilings. [Directed image means](HosoyaOrientedImageMeans.lean.in) · [Conductor support](HosoyaOrientedSieveConductor.lean.in)

Independent arithmetic enumerated 988 half-weight translation cases across seven binary depths, with 494 in each orientation. For the 163 primes \(11<p\le1000\), a direct Fibonacci recurrence found 91 unrestricted divisors, including 30 half-weight cases. A separate quadratic-algebra computation tested 200 offset fibres there. The two-square tests on the full rank found 13 upper hits, 16 lower hits, and one prime excluded by an odd obstruction.

Use the pinned external inputs from the [preceding Euler-product proof](SquareSumPrimeEulerProduct.md#replay) and pass `HosoyaOrientedUpperRelativeDensity` to the [focused notebook runner](../../README.md#replay). The audit compares the two full arithmetic predicates, the all-prime denominator, both unconditional upper limits and the conditional version. Live searches found the DeepMind issue and statement PR, and no matching Left to Solve or Open Math Agents result. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Source paper](https://arxiv.org/abs/2211.10788)

Lean 4.33.1 rebuilt and independently kernel-replayed 453 notebook modules. The development and independent audits checked 69 named declarations. Nine of 1,468 axiom reports were axiom-free. The others used only `propext`, `Classical.choice` and `Quot.sound`. The comparison matched 285 recursively resolved DeepMind sources at the pinned revision and verified 1,425 compiler object components. The analytic build reused the 370 pinned external sources documented with the preceding Euler-product result.

Codex assisted with the formalization.
