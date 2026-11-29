# Polynomial divisors on upper Hosoya progressions

Write $U_n=2F_n+F_{n+2}$. For every nonconstant $f\in\mathbb Z[X]$, offset $r\ge0$, stride $d\ge1$ and fixed $k\ge0$, the following set has natural density one:

$$
\{n\ge0:\ \text{at least }k\text{ distinct primes divide }f(n)\text{ and do not divide }U_{r+dn}\}.
$$

The relative density is also one on every progression $n=a+tj$ with $t\ge1$. In particular, $f(n)\mid U_{r+dn}$ has density zero. For **any** sequence of integers $g_n$, the equality $f(n)g_n=U_{r+dn}$ therefore has density zero. The polynomial may have repeated factors, a fixed divisor or a negative leading coefficient. At a zero of $f$, divisibility has its usual meaning in $\mathbb Z$. [Density theorem](HosoyaPolynomialDivisorDensity.lean) · [Progressions and arbitrary cofactors](HosoyaPolynomialFactorObstruction.lean)

The upstream question asks whether infinitely many primes equal an entire value of $U_n$. This theorem rules out a polynomial factor on a positive-density set of indices. Infinitude of whole prime values remains open. An earlier notebook theorem classifies factorizations $f_ng_n=U_{r+dn}$ holding at every index with both factors satisfying rational recurrences. The present theorem allows an arbitrary cofactor and measures how often the equality can hold when one factor is a polynomial in the index. [Pinned formal question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al., Question 1](https://arxiv.org/abs/2211.10788) · [Earlier classification](UnrestrictedRecurrenceFactors.md)

## Proof

1. **Find many prime moduli with a root.** Given $A,B$, there is a finite set $S$ of primes above $B$, each admitting a root of $f$ modulo $p$, with $\sum_{p\in S}1/p>A$. Apply the notebook's weighted root-count estimate to a monic irreducible factor of the integral normalization of $f$. For $p>|\operatorname{lc}(f)|$, dividing a root by the leading coefficient gives a root of $f$ modulo $p$. The number of roots of the monic factor is at most its degree. [Root transfer and reciprocal mass](HosoyaPolynomialPrimeRoots.lean) · [Weighted root-count estimate](../../erdos/478/Erdos478MeanDeficit.lean)
2. **Bound how often the same prime divides both values.** Choose one root class $a_p$ per prime. If $i<j$ lie in that class and $p$ divides both corresponding Hosoya values, write $j-i=pt$. The Fibonacci return condition gives $p\mid F_{dpt}$, hence $p\mid F_{dt}$ for $p\ne5$. If $p>F_{dB}$, then $t>B$. At most $X/(pB)+1$ indices below $X$ in that class can share the prime with the Hosoya value. [Spacing estimate](HosoyaPolynomialDivisorSpacing.lean) · [Fibonacci return condition](LucasFibonacciProgressionDivisors.lean) · [Frobenius step](HosoyaPrimePowerIndices.lean)
3. **Count missing divisors.** Let $V$ count the selected root classes visited by $n$ and $J$ count those visits for which $p\mid U_{r+dn}$. On a full period of the chosen primes, $V$ has mean $M=\sum_{p\in S}1/p$ and variance at most $M$ by pairwise independence. The spacing bound gives $\mathbb E[J]\le M/B+|S|/X$. When $M\ge4k$, an index with fewer than $k$ missing primes satisfies $M^2\le4(V-M)^2+4MJ$. The exceptional fraction is at most $4/M+4/B+4|S|/(MX)$. Choose $M,B$ large and then let $X$ grow. Rounding up to the next complete period costs a factor of at most two for all sufficiently large $X$. [Residue variance](HosoyaPolynomialResidueVariance.lean) · [Shared primes](HosoyaPolynomialOverlapMass.lean) · [Finite sieve](HosoyaPolynomialFiniteSieve.lean)

Corvaja and Zannier proved density zero for integral quotients of recurrences under a non-recurrence hypothesis on the quotient. Sanna gives a quantitative upper bound in Theorem 1.5 and a factor-count exponent for polynomial denominators in Corollary 1.1. Mastrostefano and Sanna study the density of a prescribed gcd when the polynomial splits over the rationals. The Lean statement here counts distinct prime divisors of the polynomial value that miss the Hosoya value, for arbitrary nonconstant integer polynomials. [Sanna, *Distribution of integral values for the ratio of two linear recurrences*](https://arxiv.org/abs/1703.10047) · [Mastrostefano–Sanna, *On numbers n with polynomial image coprime with the nth term of a linear recurrence*](https://arxiv.org/abs/1805.05114)

## Replay

From the notebook root, use the pinned Lean 4.33.1 environment and Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`.

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaPolynomialFactorObstruction)
```

The endpoint declarations are `missing_prime_density_one`, `missing_prime_density_on_progression`, `polynomial_divisibility_density_zero` and `polynomial_factorization_density_zero` in `Arxiv.«2211.10788».PolynomialEscape`. The independent replay rebuilt and kernel-checked 13 notebook modules. All 12 named axiom reports in the seven new modules use only `propext`, `Classical.choice` and `Quot.sound`. All 282 transitive Formal Conjectures source files matched the pin. A separate integer check compared 37,258 modular values at prime divisors of four sample polynomials against the direct Fibonacci formula. A complete interval of length $13\cdot17\cdot29=6409$ also gave the exact variance $M-\sum_{p\in S}1/p^2$ for one root of $X^2+1$ per prime. [Replay environment](../../README.md#replay)

The live DeepMind statement matched the pinned source. Searches of DeepMind issues and PRs, Open Math Agents, Left to Solve and the personal notebook found the original question and earlier Hosoya results on other divisibility and factorization questions. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve solved index](https://lefttosolve.com/api/solved?source=deepmind)

Codex assisted with the formalization.
