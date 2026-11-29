# An unconditional upper density for prime divisors of the Hosoya diagonals

Let $U_n=2F_n+F_{n+2}$ and $V_n=2F_{n+2}+F_n$. Of all primes up to $X$, let $D(X)$ be the proportion dividing some term of either sequence. Write $D_s(X)$ for the proportion which also satisfy that $5$ is a square modulo $p$. For Stephens's constant $S=\prod_{\ell\ {\rm prime}}(1-\ell/(\ell^3-1))$, the following bounds hold unconditionally.
$$
\limsup_{X\to\infty}D_s(X)\le {712671\over1569610}S,\qquad
\limsup_{X\to\infty}D(X)\le {1573727\over1569610}S .
$$
The declarations `ordinary_split_upper` and `ordinary_diagonal_upper` express these inequalities by eventual strict bounds for every real threshold above the right side. The split proportion uses all primes in its denominator. The two diagonals have identical prime support. Moree and Stevenhagen give these constants as densities under GRH for the Lagarias sequence. Their split coefficient appears in equation (4.2). The finite-field argument here yields one-sided bounds. [Ordinary count declarations](HosoyaSplitOrdinaryDivisors.lean.in) · [Prime support](HosoyaDicksonPrimeSupport.lean) · [Moree and Stevenhagen, pp. 8–9](https://arxiv.org/pdf/math/9912253#page=8)

## The finite test

At a split prime $p>11$, fix a square root $s$ of $5$ and a generator of $\mathbb F_p^\times$. Write $a,b$ for the discrete logarithms of $(-3+s)/2$ and $(27+7s)/22$ respectively. If $p$ divides some $U_n$, then $u=\gcd(p-1,a)$ divides $v=\gcd(p-1,b)$. For a finite set $T$ of primes and depth $k$, keep $p$ when each $\ell^e\mid u$ with $\ell\in T$, $1\le e\le k$ also divides $v$. At a given $\ell$ the signed sum of the two joint divisibility indicators at consecutive levels telescopes to the indicator of this test. Multiplication gives a finite sum over $i\mid n$ of signed simultaneous power-residue conditions. [Divisor implication](HosoyaSplitDivisorIndex.lean) · [Local inversion](HosoyaSplitPointwiseInversion.lean) · [Finite box](HosoyaSplitFiniteDegreeSum.lean)

For each term, use the joint splitting of $\Phi_n(X)$, $X^2-5$, $X^{2n}+3X^n+1$, and $X^{2i}-27\cdot11^{i-1}X^i+11^{2i}$. Over $\mathbb Q$, their common splitting field has the mixed Lagarias degree. At all sufficiently large split primes the four polynomials split completely exactly when $n\mid u$ and $i\mid v$. Fixed-field Chebotarev therefore gives each indicator the reciprocal field degree as its ordinary prime mean. The cutoff discards only finitely many primes for each fixed box. [Polynomial tests](HosoyaSplitRadicalTests.lean) · [Field degree](HosoyaSplitTestFieldDegrees.lean) · [Finite-field equivalence](HosoyaSplitPrimeSplittingTests.lean) · [Chebotarev for a family](HosoyaCompleteFamilyDensity.lean)

Put $F_\ell(k)=1-\ell(1-\ell^{-3k})/(\ell^3-1)$. If $T$ contains $2,5,11$ and $k\ge1$, the surviving split-prime proportion tends to
$$
 {2F_5(k)-1\over2}
 \left({F_{11}(k)\over2}+
    \left(2F_2(k)-{5\over4}\right)(2F_{11}(k)-1)\right)
 \prod_{\ell\in T\setminus\{2,5,11\}}F_\ell(k).
$$
The two summands separate the cases of odd and even $i$. The conductor at $11$ contributes an extra factor only in the even case. First taking the depth to infinity, then increasing the finite prime set, gives $712671S/1569610$. Every box contains all split prime divisors up to finitely many exceptions. This inclusion gives the upper bound without interchanging an infinite signed sum with the prime limit. Adding the earlier inert bound gives the result for both diagonals. [Conductor corrections](HosoyaSplitConductorCharacters.lean) · [Finite product](HosoyaSplitFiniteEulerProduct.lean) · [Limit](HosoyaSplitStephensUpper.lean) · [Inert bound](InertDivisorDensity.md)

DeepMind asks whether infinitely many primes are equal to an entire $U_n$. That question and the matching unconditional lower density for divisors remain open here. [Canonical prime-values declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al., Question 1](https://arxiv.org/pdf/2211.10788#page=2)

## Checks and replay

A finite computation tested all 4,776 split primes $11<p\le100{,}000$. Of those, 2,506 passed the full subgroup-index divisibility condition. For $T=\{2,3,5,11\}$ the survivor counts at depths one, two and three were 2,906, 2,659 and 2,625. All 14,328 pointwise inversions agreed. Summing the 81, 625 and 2,401 signed terms gave the exact box means $8257/27225$, $216553119107/782707860000$ and $874204976898178931/3196383223275000000$.

Lean 4.33.1 rebuilt and independently kernel-replayed 197 notebook modules. The 734 axiom reports covered all 53 named theorems in the separate audit. Every report used only `propext`, `Classical.choice` and `Quot.sound`. All 283 compiler-resolved Formal Conjectures sources matched `f606af160664c5a10952e9a957b100a1cd45bbeb` at Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The analytic specialization reused the checked external manifests for 197 Tau Ceti modules and 15 PNT+/Architect modules.

The pinned and live DeepMind files agreed at blob `5d698657ce6cc0bce098641722c9db16e9a70ab7`. The pre-proposal search located the prime-values issue and statement PR. Searches of OMA and 24,622 LTS records returned no matching split-divisor density formalization. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [OMA](https://github.com/lefttosolve2/open-math-agents) · [LTS](https://lefttosolve.com/api/solved?source=deepmind)

The core endpoint `HosoyaSplitStephensUpper` replays with the ordinary notebook runner. For the unconditional specialization, prepare the analytic snapshot and its two pinned packages using the earlier ordinary-count instructions. Materialize the new endpoint alongside the three existing input templates. [Core replay](../../README.md#replay) · [Tau Ceti and PNT+ setup](PrimaryTowerDensity.md#scope-and-replay) · [Inert specialization](InertDivisorDensity.md#canonical-question-and-replay)

~~~sh
ordinary="$snapshot/research/arxiv/2211.10788/HosoyaSplitOrdinaryDivisors.lean"
cp "$ordinary.in" "$ordinary"
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH:$3"
  export LEAN_SRC_PATH="$1/vendor:$1:$LEAN_SRC_PATH:$4"
  python3 "$2/scripts/replay-research" HosoyaSplitOrdinaryDivisors
' sh "$PORT_LEAN" "$snapshot" "$pnt_path" "$pnt_src")
~~~

Codex assisted with the formalization.
