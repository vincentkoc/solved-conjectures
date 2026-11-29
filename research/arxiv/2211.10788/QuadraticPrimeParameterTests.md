# Prime and almost-prime parameters at quadratic Hosoya indices

For the upper Hosoya sequence $U_n=F_n+L_{n+1}$, a prime parameter in the index $p(p+1)$ imposes **no restriction detectable by congruences**. An integer candidate $q$ passes the tests at arbitrarily large primes $p$ modulo every positive $M$ if and only if $q=U_{m(m+1)}$ for some natural $m$. The prime $5=U_2$ passes them all, although no prime $p$ gives $U_{p(p+1)}=5$. There are unboundedly many integer false positives, obtained by taking composite $m$. The theorem makes no assertion that infinitely many of them are prime. [Prime-parameter theorem and counterexample](HosoyaPronicPrimeParameterTests.lean)

This differs from the earlier result for $p^2$, where congruences detect occurrence of a prime candidate exactly. Here $m$ and $-1-m$ are the two roots in the index fibre. They are coprime. At different prime powers it can be necessary to use different roots to produce a prime parameter. The original problem asks whether infinitely many distinct primes equal $U_n$ at any index. Both results use its exact definition $U_n=2F_n+F_{n+2}$ and leave that infinitude open. [Power indices](PowerIndexCongruenceTests.md) · [Pinned Lucas–Fibonacci declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al.](https://arxiv.org/abs/2211.10788)

## General monic quadratics

Fix $b,c,r\ge0$, $d>0$, a factor count $k\ge0$ and a positive integer $E$. Write $Q(n)=n^2+bn+c$. Consider tests of $U_{r+dQ(n)}\equiv y\pmod M$ with $M>0$ coprime to $E$, where $n>0$ has exactly $k$ prime factors counted with multiplicity.

These tests admit arbitrarily large $n$ at each modulus exactly when there exist signed integers $u,v$ such that
$$
u+v=-b,\qquad g=\gcd(|u|,|v|)>0,\qquad \Omega(g)<k,\qquad U_{r+d(c-uv)}=y.
$$
The last expression uses the bilateral extension of the recurrence. Ordinary tests without the size condition also admit every value actually attained at an admissible $n$. For prime parameters the gcd condition is simply $g=1$. In the pronic case the statement holds for each positive factor count and each prescribed finite deletion of testing primes. [Full classification](HosoyaMonicQuadraticIndexTests.lean) · [Bounded signed-index recovery](HosoyaIndexMapLocalLimits.lean)

To recover the roots, first use the finite set of signed indices giving the candidate. One product modulus eliminates all candidates that fail an index congruence test. Completing the square then forces the discriminant of a surviving quadratic fibre to be an integer square, so its monic polynomial factors as $(n-u)(n-v)$. Testing modulo $g^2$ forces $g\mid n$. An arbitrarily large $n$ divisible by $g$ needs more than $\Omega(g)$ factors. Conversely, after division by $g$, the two roots are coprime. At each prime power choose a root that is a unit, combine them by the Chinese remainder theorem and use primes in progressions for the remaining factors. The proof handles coincident roots and the zero constant term. [Integral-root and divisibility proofs](HosoyaQuadraticRootContent.lean) · [Unit-root construction](HosoyaQuadraticUnitRoots.lean) · [Exact factor budget](HosoyaQuadraticFactorBudgets.lean)

At $k=1$ the local polynomial condition is classical prime-intersectivity, also called intersectivity of the second kind. Rice treats intersective quadratic polynomials, and Lê and Spencer discuss intersectivity on units for general polynomials. The Lean proof derives the arithmetic criterion and transports it to the Hosoya orbit. [Rice, *Improvements and extensions of two theorems of Sárközy*](https://getd.libs.uga.edu/pdfs/rice_alex_j_201208_phd.pdf) · [Lê and Spencer, *Intersective polynomials and Diophantine approximation*](https://home.olemiss.edu/~leth/papers/intersective_polynomials_II_2.pdf)

## Verification

Independent integer arithmetic tested all 76,880 combinations of two signed roots in $[-15,15]$ and a modulus from 1 to 80 for the unit-root criterion. It also checked all 2,336 local roots modulo the square of the positive common gcd in those ranges. The unbounded classification is proved in Lean.

Lean 4.33.1 rebuilt 21 proof modules and a separate audit module from frozen sources. All 22 passed independent kernel replay. All 80 axiom reports, including the 14 explicitly audited declarations, used only `propext`, `Classical.choice` and `Quot.sound` or a subset. All 282 recursively resolved Formal Conjectures sources matched `f606af160664c5a10952e9a957b100a1cd45bbeb`, with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`.

The live DeepMind declaration matched its pinned blob `5d698657ce6cc0bce098641722c9db16e9a70ab7`. Searches of DeepMind and Open Math Agents found no corresponding pronic prime-parameter classification. The Left to Solve registry had no entry matching the upstream problem. Earlier notebook results cover prime-power indices, quadratic indices without the prime-parameter condition and bounds on joint fibres. [DeepMind formalization](https://github.com/google-deepmind/formal-conjectures/pull/8155) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://www.lefttosolve.com/api/solved?source=deepmind) · [Quadratic indices](https://github.com/vincentkoc/solved-conjectures/pull/333) · [Joint fibres](https://github.com/vincentkoc/solved-conjectures/pull/451)

Codex assisted with the formalization.