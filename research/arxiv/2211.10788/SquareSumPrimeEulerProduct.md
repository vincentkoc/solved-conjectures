# An Euler product for prime divisors at sums of two squares

Put \(U_n=2F_n+F_{n+2}\) and \(V_{m+2}=2F_{m+2}+F_m\). Count a prime \(p\le X\) once if it divides some \(U_{x^2+y^2}\), with \(x,y\ge0\). For the lower diagonal use the indices \(x^2+y^2=m+2\). Under the uniform upper estimate on short source coindex counts, both counts divided by \(\pi(X)\) tend to
\[
\delta=\frac{1191415975}{2028120192}
 \prod_{\substack{q\ {\rm prime}\\q\ne2,5,11}}
 \left(1-\frac{q}{q^3-1}
 -{\bf1}_{q\equiv3\bmod4}\frac{(q-1)q^3}{(q^3-1)(q^4-1)}\right).
\]
The kernel enclosure is \(0.481<\delta<0.482\). The product and its enclosure are unconditional. The identification with either prime count assumes a nonnegative \(C\) and `uniformShortBound rankPrimes C`. An alternative theorem derives that estimate from the stated uniform prime-ideal bound on the source fields. At every fixed collection of primes and fixed depth the prime average is unconditional. [Euler product and density limits](HosoyaNormPrimeEulerDensity.lean.in) · [Checked enclosure](HosoyaNormEulerEnclosure.lean.in) · [Previous conditional common density](ReflectedNormDensity.md)

The upstream declaration asks for infinitely many prime *values* of \(U_n\). Moree and Stevenhagen calculate the density of primes dividing the unrestricted Lagarias sequence under their analytic hypothesis. The square-sum index restriction changes the local factors, and the two diagonals can give different answers at an individual prime. [DeepMind statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Hosoya diagonals](https://arxiv.org/abs/2211.10788) · [Unrestricted prime divisors](https://arxiv.org/abs/math/9912253)

## Local calculation

For each regular odd prime \(q\), failure of unrestricted divisibility costs \(q/(q^3-1)\). A disjoint valuation obstruction to a sum of two squares contributes the extra term when \(q\equiv3\bmod4\). At \(2,5,11\) the known finite Galois image couples the parities of both translation coordinates to quadratic characters. After conditioning on the two odd signs, the four dyadic averages in the order \(++,+-,-+,--\) are \(17/21,1/2,5/12,3/4\). If \(\beta_q\) denotes the displayed regular-factor expression, the positive and negative sign masses at each \(q=5,11\) are \(\beta_q-1/2\) and \(1/2\). Summing the four products gives the rational coefficient. [Dyadic matrix](HosoyaNormDyadicMatrix.lean) · [Odd character sectors](HosoyaNormOddCharacterSectors.lean) · [Ramified correction](HosoyaNormRamifiedCorrection.lean.in)

At a prime already dividing the sequence, the projective root counts at finitely many translated indices detect whether a level divides \(p-(5/p)\). This recovers the dyadic order test needed for the weight \(1/2\) when exactly one orientation survives. In comparing the finite prime average with the exact count, three errors remain: a large source coindex, a large prime square dividing \(p-(5/p)\), and a deep valuation at one of finitely many small primes. The uniform hypothesis controls the first. The large-square bound and the two residue classes at each small prime control the other two. Passing to the limits first in depth and then in the prime cutoff gives the product. [Offset test](HosoyaNormPrimeOffsetDepth.lean) · [Finite comparison](HosoyaNormShareApproximation.lean.in)

An independent enumeration at all 90 primes \(11<p\le500\) found 52 sequence divisors. It checked 360 dyadic observations and 5,400 projective fibre counts directly. For a numerical comparison, outward rounding at scale \(10^{18}\) through \(q=200000\) gave
\[
0.481714056991555903\le\delta\le0.481721282810816047 .
\]
This narrower interval is a separate integer calculation. For \(q\ge2\) the second loss is bounded by the first, hence \(1-\beta_q<3/q^2\). The remaining product after \(N\) lies between \(1-3/N\) and 1. The Lean enclosure uses a prefix through 2,048 and a telescoping tail bound. [Rational prefix error](HosoyaNormEulerTail.lean.in)

## Replay

Reuse the pinned external inputs for the [square-sum divisor density](RepresentedDivisorDensity.md#replay). In a fresh notebook snapshot materialize its external-dependent templates alongside their sources and run `HosoyaNormEulerEnclosure` as described in the [focused replay instructions](../../README.md#replay). The generated comparison unfolds the prime-value predicate, both represented-index divisor predicates, the all-prime denominator, the rational correction, and every ordinary Euler factor. Live searches of DeepMind, Left to Solve, Open Math Agents and the notebook identified the upstream prime-value issue and statement. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement pull request](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)

Independent kernel replay on Lean 4.33.1 checked 439 notebook modules and all 270 named declarations. Of 1,646 axiom reports, 18 were axiom-free. The remaining reports used only `propext`, `Classical.choice` and `Quot.sound`. All 285 recursively resolved Formal Conjectures sources matched the pin, and the 1,425 compiler-object components matched their recorded digests.

Codex assisted with the formalization.
