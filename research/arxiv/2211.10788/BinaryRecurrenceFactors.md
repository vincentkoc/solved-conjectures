# Binary recurrence factors on the upper Hosoya diagonal

Write $U_n=2F_n+F_{n+2}$. Fix $r\ge 0$ and $d\ge 1$. Suppose $f$ and $g$ are integer sequences, each satisfying a homogeneous recurrence $x_{n+2}=t x_{n+1}+s x_n$ with its own rational coefficients. If $f_ng_n=U_{r+dn}$ for every $n\ge 0$, then **one of the two sequences equals $c\varepsilon^n$ for every $n\ge 0$**, where $c$ is an integer and $\varepsilon\in\{1,-1\}$. The same factor and sign work for every index. Repeated roots, zero characteristic roots and recurrences of order one are included. [Classification in Lean](HosoyaBinaryFactorClasses.lean)

The possible magnitudes are exactly the positive divisors of $\gcd(U_r,F_d)$. For either sign ratio and each such $|c|$, the pointwise cofactor is an integer sequence satisfying a rational binary recurrence. In particular the full sequence ($d=1$) admits only unit factors of this form. At $(r,d)=(1,3)$, the content is $\gcd(4,2)=2$, and $2(-1)^n$ has cofactor $2,-7,30,-127,\ldots$. [Converse and content in Lean](HosoyaBinaryProgressionContent.lean)

## Proof

Write the upper sequence over $K=\mathbb Q(\sqrt5)$ as $A\alpha^n+B\beta^n$ on the given progression, where $\alpha=\phi^d$ and $\beta=\bar\phi^d$. Both coefficients are nonzero. A place above 11 gives odd valuation to $-A/B$ at every offset. Consequently this ratio has no square root in $K$. [Binet formula and nonsquare](HosoyaBinaryAmplitudes.lean) · [Valuation at 11](HosoyaElevenAdicRatio.lean)

Over an algebraic closure, each binary factor has either two active roots or one root with a polynomial coefficient after the first two indices. If both have two distinct active roots, the four product frequencies must collide. On doubling the stride the target frequency ratio is a square in $K$. Cancellation of the middle frequency then forces $-A/B$ to be a square in $K$ as well. If fourth powers of the roots coincide in one factor, they coincide in both. Restricting to every fourth term would give a geometric target, contradicting its nonzero two-by-two Hankel determinant. [Root collisions and descent](HosoyaBinaryRootPairs.lean) · [Square obstruction](HosoyaBinarySquareObstruction.lean)

For the remaining factor, independence of polynomial multiples of distinct exponentials forces its polynomial coefficient to be constant. Its integer values therefore form a geometric tail. For each prime, the valuations of a geometric divisor form an arithmetic progression. A late Fibonacci return to the initial divisibility class bounds the valuation at arbitrarily large indices, and nonnegativity bounds it below. Thus the progression is constant at every prime and the geometric ratio is $1$ or $-1$. [Polynomial coefficients](HosoyaBinaryGeometricFactor.lean) · [Integer geometric divisors](HosoyaGeometricDivisors.lean)

Multiplying the complementary factor by the signed factor’s value at index two gives a binary sequence with a two-root tail. Substitution in the recurrence forces its characteristic roots to be the two active roots of the tail. Their product is nonzero, so the recurrence determines the first two terms backwards. This gives the factorization from index zero, including when the originally supplied recurrences allow zero roots. The earlier Fibonacci return-rank theorem gives the progression content. Dividing by a fixed divisor and twisting by $\varepsilon^n$ realizes the converse. [Backward uniqueness](HosoyaBinaryTailExtension.lean) · [Return-rank theorem](LucasFibonacciProgressionDivisors.lean)

## Relation to prime values

Grantham and Granville discuss products of nonperiodic integer recurrences as an obstruction to prime values. The classification above treats order at most two in **both** factors. Higher orders permit a concrete counterexample to the same classification. On the full sequence take $f_n=U_n$ at even indices and $1$ at odd indices, and interchange the two choices for $g_n$. Both are unbounded, their product is $U_n$, and each satisfies the order-six recurrence with shift polynomial $(X^2-1)(X^4-3X^2+1)$. On each parity the constant subsequence is killed by the first factor, and the upper subsequence by the second. [Grantham–Granville, §2.3](https://arxiv.org/pdf/2307.07894#page=6)

DeepMind’s `infinitely_many_lucas_fibonacci_sum_primes` asks whether infinitely many primes **equal** a whole upper value. That question remains open. The earlier notebook irreducibility theorem concerns polynomials representing the terms at Fibonacci pairs. Here the factors may be any two integer sequences with rational binary recurrences. [Canonical definition and question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al.](https://arxiv.org/abs/2211.10788) · [Polynomial index forms](IndexForms.md)

The live canonical file matched the pinned blob. The DeepMind issue and its merged PR introduced the statement. Targeted searches of DeepMind and Open Math Agents issues and PRs, the personal notebook and the Left to Solve solved list found no matching binary factor classification. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [LTS solved records](https://lefttosolve.com/api/solved?source=deepmind)

## Replay

The result declarations are `binary_factor_classification` and `signed_factor_iff` in `Arxiv.«2211.10788».HosoyaRecurrenceProducts`. With Lean 4.33.1 and the pinned Formal Conjectures checkout, run from the notebook root. [Replay environment](../../README.md#replay)

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaBinaryProgressionContent)
```

Lean 4.33.1 rebuilt and separately kernel-replayed all 20 notebook modules. All 280 transitive Formal Conjectures sources matched the pinned commit byte for byte. The 24 named axiom reports in the 17 new modules contain only `propext`, `Classical.choice` and `Quot.sound`. An independent integer calculation checked the content and both signed cofactor recurrences on 1,280 offset–stride pairs.

Codex assisted with the formalization.
