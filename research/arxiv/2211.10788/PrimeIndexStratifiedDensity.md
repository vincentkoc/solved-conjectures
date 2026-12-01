# Prime-index Lucas–Fibonacci divisors on quadratic residue classes

For \(U_n=2F_n+F_{n+2}\), count each prime \(p\le X\) that divides \(U_q\) for at least one prime \(q\). A prime is inert here when \(5\) is a nonsquare modulo \(p\). Define
\[
 P=\prod_{\ell\ {\rm odd\ prime}}\left(1-\frac{2\ell}{\ell^3-1}\right).
\]
Under the two short conductor estimates below, the following limits hold. Every row uses the denominator \(\pi(X)\), the number of **all** primes through \(X\). [Density theorem](HosoyaStratifiedOrderDensity.lean.in) · [Product and coefficients](HosoyaStrataConductorLimits.lean)

| Counted primes dividing a prime-index term | Limiting fraction of all primes |
| --- | ---: |
| \(p\equiv3\pmod4\) | \(37333P/149112\) |
| \(5\) nonsquare modulo \(p\) | \(1085P/3924\) |
| \(5\) nonsquare and \(p\equiv1\pmod4\) | \(1085P/7848\) |
| \(5\) nonsquare or \(p\equiv3\pmod4\) | \(4829P/12426\) |

The last constant lies strictly between \(6/25\) and \(1/4\). Thus, under the hypotheses, for all sufficiently large \(X\) more than \(6/25\) of all primes through \(X\) divide a prime-index term. The first and third rows are disjoint and give the fourth. Each constant is also an unconditional upper bound on the upper relative density for its row. The remaining case with both \(5\) and \(-1\) squares has no exact value here. [Rational enclosure](HosoyaPrimeIndexStrataEnclosure.lean) · [Earlier global upper bound](PrimeIndexDivisorSupport.md)

For a prime \(p>11\), let \(z_p\) be the Fibonacci rank, \(o_p\) the order of a lift of trace \(27/11\), and \(N_p=p-(5/p)\). Put \(I_p=N_p/z_p\) and \(J_p=N_p/o_p\). Assume a common constant \(C\ge0\) bounds each count of primes \(11<p\le X\) with \(\ell\mid I_p\), respectively \(\ell\mid J_p\), by
\[
 \frac{CX}{\ell(\ell-1)\log X}+C\sqrt X(\log X)^2.
\]
Both estimates run over all sufficiently large \(X\) and every prime \(11<\ell\le\sqrt X/(\log X)^4\). DeepMind asks whether infinitely many primes **equal** some \(U_n\). This remains open. [Joint coindex law](JointCoindexDistribution.md) · [Exact hypotheses](HosoyaPairedConductorApproximation.lean.in) · [Pinned conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Original paper](https://arxiv.org/abs/2211.10788)

## Why the dyadic tests stop

Outside a set of relative density zero, a prime-index divisor is characterized by \(I_p=J_p\). For \(p\equiv3\pmod4\), the source coindex is odd. Equality of its dyadic valuation with that of the target is then exactly the test that \(-11\) is a square. For an inert prime with \(p\equiv1\pmod4\), the group has order \(p+1\equiv2\pmod4\). Each coindex consequently has dyadic valuation at most one, so the same quadratic test is sufficient. Within a bounded coindex range, finitely many odd prime-power root tests decide the rest. [Dyadic criterion](HosoyaDyadicIndexStrata.lean) · [Odd tests](HosoyaOddCoindexAgreement.lean) · [Density-zero exceptions](IsolatedPrimeDensity.md)

An odd prime \(\ell\) contributes the equality factor \(1-2\ell/(\ell^3-1)\). On inert primes for which \(-11\) is a square, the slope characters at 5 and 11 both have sign \(-1\). Their joint weight makes the two corresponding local factors equal to one before normalization. Requiring \(-1\) to be a square introduces a factor \(1/2\). On the \(p\equiv3\pmod4\) stratum, summing the two allowed sign patterns gives a different rational coefficient. Finite character averages and the rational enclosure require no short conductor hypotheses. The hypotheses justify passing from a growing bank of necessary tests to an exact limit for the divisors themselves. [Frobenius characters](HosoyaInertAgreementFrobenius.lean) · [Odd factors](HosoyaInertAgreementFactors.lean) · [Finite mean](HosoyaInertAgreementProduct.lean) · [Conductor comparison](HosoyaStrataShareApproximation.lean.in) · [Moree and Stevenhagen on prime divisors of the Lagarias sequence](https://jtnb.centre-mersenne.org/item/JTNB_2001__13_1_241_0/)

A separate calculation found equal orders at 5,012 of the 17,979 primes \(11<p\le200{,}000\). Of these, 3,208 were inert, 2,877 had \(p\equiv3\pmod4\), and 1,596 were inert with \(p\equiv1\pmod4\). Their union contained 4,473 primes. Truncation of the product at 200,000 gives \(4829P/12426\approx0.2477991\). The kernel-checked enclosure for the infinite product comes from exact arithmetic through 61 followed by a telescoping tail.

## Replay

Use the [joint coindex replay](JointCoindexDistribution.md) with the same immutable analytic inputs. In the separate snapshot, also materialize the two adjacent templates as `HosoyaStrataShareApproximation.lean` and `HosoyaStratifiedOrderDensity.lean`. Pass `HosoyaStratifiedOrderDensity` to the notebook runner from the pinned Formal Conjectures Lake environment.

The independent replay checked 358 notebook modules and 283 pinned Formal Conjectures sources. The audit recorded 1,263 axiom reports, including all 66 named declarations and eight reports with no axioms. Every other report used only `propext`, `Classical.choice`, and `Quot.sound`.

Codex assisted with the formalization.
