# A quarter-exponent bound for quasiperfect numbers

For every real \(\varepsilon>0\), there is an \(x_0(\varepsilon)\) such that for all real \(x\ge x_0(\varepsilon)\),
\[
 \#\{1\le n\le x:\sigma(n)=2n+1\}\le x^{1/4+\varepsilon}.
\]
Here \(\sigma(n)\) is the sum of the positive divisors. The condition is the original DeepMind predicate. Whether it holds for any \(n\) remains open. [Pinned existence question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/QuasiperfectNumbers.lean) · [Integer and real cutoffs, literal type comparison](QuasiperfectQuarterCount.lean)

This formalizes the quasiperfect specialization of Theorem 1.1 of Paul Pollack and Carl Pomerance. Their theorem counts all \(n\) with odd \(\sigma(n)\) and \(\sigma(n)\equiv a\bmod n\), and gives a sharper explicit subpower factor uniformly for a range of \(a\). The Lean theorem above uses \(a=1\) and the full quasiperfect equation. [Pollack and Pomerance, *On the distribution of some integers related to perfect and amicable numbers*](https://math.dartmouth.edu/~carlp/quasi-CM.pdf)

## Divisors at a prescribed scale

Write \(\tau(n)\) for the number of positive divisors of \(n\). If \(n=ab\) is quasiperfect, \(\gcd(a,b)=1\), and \(b>1\), multiplicativity gives \(\sigma(a)\sigma(b)=2ab+1\). Consequently \(\sigma(a)<2a\) and \(b<\sigma(a)(\sigma(b)-b)\). Each proper divisor of \(b\), multiplied by the least prime factor of \(b\), is at most \(b\). This bounds the next prime in terms of \(a\) and the divisor count. Adding one full prime power at a time shows that every \(1\le y\le n\) has a divisor \(d\mid n\) with \(d\le y\le 2\tau(n)d\). [Least prime factor bound](QuasiperfectPrimeSpacing.lean) · [Divisor interval](QuasiperfectDenseDivisors.lean)

Cattaneo's odd-square restriction gives \(n=(ef)^2\). Take \(e\) to contain exactly the full prime powers of the square root supported on \(d\). Then \(d\mid e^2\), \(\gcd(e,f)=1\), and \(\sigma(e^2)\mid 2e^2f^2+1\). For odd \(m\), \(Az^2=-1\bmod m\) has at most \(\tau(m)\) solutions. A solution identifies its fiber with a subset of the square roots of unity. The proof counts these using the cyclic unit groups at odd prime powers and the Chinese remainder theorem. [Odd-square proof](QuasiperfectOddSquare.lean) · [Coprime factors](QuasiperfectScaleFactorization.lean) · [Roots modulo odd integers](QuasiperfectSquareRootCount.lean) · [Finite cofactor count](QuasiperfectCofactorResidues.lean)

## Summation

For \(k\ge1\), take \(X=T^{8k}\) and \(y=T^{2k}\). For sufficiently large \(T\), the relevant divisor counts are at most \(T\), and the chosen \(e\) is at least \(D=T^{k-1}\). The allowed cofactors for a fixed \(e\) number at most \((T^{4k}/e^3+1)\tau(\sigma(e^2))\). Sum the inverse-cube term over all \(e\ge D\), using the finite bound \(2/D^2\). For the constant term, bound the number of distinct admissible \(e\). For each \(d\le y\), reducing the exponents in \(e\) modulo \(4k\) gives \(e=u^{4k}v\) with \(u\le T\) and \(v\mid d^{4k}\). This yields at most \((T+1)T\) possibilities per \(d\). [Support count](QuasiperfectSupportCount.lean) · [Uniform divisor estimate](../../arxiv/1104.1579/CunninghamJonesUniformDivisors.lean) · [Aggregate cofactor bound](QuasiperfectAggregateCount.lean)

The canonical count through \(T^{8k}\) is eventually at most \(5T^{2k+3}\) for each fixed \(k\ge1\). Rounding \(X^{1/(8k)}\) upward and taking \(k\) large in terms of \(\varepsilon\) gives the stated bound at every cutoff. [Coverage of the original predicate](QuasiperfectCanonicalCoverage.lean) · [Finite estimate](QuasiperfectFiniteCount.lean) · [Power cutoffs](QuasiperfectPowerCutoffs.lean)

All public declarations are in `QuasiperfectNumbers.DivisorSpacing`. Replay `QuasiperfectQuarterCount` with the [notebook runner](../../../scripts/replay-research) in the pinned Lake environment.

Independent Lean 4.33.1 kernel replay checked 17 objects and 24 named axiom reports. All reported axioms belong to `propext`, `Classical.choice` or `Quot.sound`.
