# Multiplicative independence in moving Lucas–Fibonacci windows

Let $U_j=F_j+L_{j+1}$ and $V_j=F_j+L_{j-1}$. Take any subset $T$ of the two diagonals at physical indices $n+2$ through $n+H+2$. If $4(H+1)(H+10)<n$, these values are multiplicatively independent over the integers. Thus $\prod_{u\in T}u^{e_u}=1$ in the nonzero rationals holds exactly when every $e_u=0$. The cutoff is uniform in $T$ and allows $H$ to grow on the order of $\sqrt n$. At early indices $U_2=V_3=5$, so independence can fail. [Window theorem](HosoyaIndependentMovingWindows.lean) · [Index convention](LucasFibonacciToralGaps.lean)

There is also an integer $1\le d\le |T|!(n+H+3)^{|T|}$ such that for every integer $k$ coprime to $d$, the product is a rational $k$th power exactly when $k$ divides every exponent. This includes every prime exponent larger than the displayed bound. The earlier result with an arbitrary fixed set of allowed prime factors and all exponents assumed explicit Diophantine bounds. The independence and coprime-exponent statements here are unconditional. Neither establishes the infinitude of primes equal to $U_j$. [Determinant and power criterion](HosoyaWindowExponentDeterminant.lean) · [Earlier conditional criterion](HosoyaPowerWindows.lean) · [DeepMind prime-values question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al.](https://arxiv.org/abs/2211.10788)

For distinct sites $u,v$ at distance at most $H$, the shift determinant bounds $\gcd(u,v)$ by $2^{H+10}$. Each squared value is at least $2^n$. The index hypothesis therefore gives $\prod_{v\ne u}\gcd(u,v)<u$ at every site. Comparing prime factorizations gives a prime $p_u$ with $v_{p_u}(u)>\sum_{v\ne u}v_{p_u}(v)$. The matrix with rows indexed by these primes is strictly diagonally dominant, so its integer determinant is nonzero. Taking valuations of a rational power relation and multiplying by the adjugate shows $k\mid d e_u$ for each site, with $d$ the absolute determinant. [GCD bound](LucasFibonacciIsolatedDivisors.lean) · [Dominant valuations](HosoyaWindowDominance.lean) · [Matrix argument](HosoyaValuationMatrix.lean) · [Signed rational products](HosoyaSignedValuationRows.lean)

## Verification

An independent integer calculation checked the strict gcd-product inequality at 288 sites in 18 full two-diagonal windows, including 34 sites in a single window.

Lean 4.33.1 rebuilt 15 proof modules and a separate audit module from frozen sources. All 16 passed independent kernel replay. The 78 axiom reports covered all 16 named declarations and used only `propext`, `Classical.choice` and `Quot.sound`. All 282 compiler-resolved Formal Conjectures sources matched `f606af160664c5a10952e9a957b100a1cd45bbeb`, with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

The live DeepMind source remained byte-identical to the pin (blob `5d698657ce6cc0bce098641722c9db16e9a70ab7`). Searches of DeepMind issues and PRs, the personal notebook, and Open Math Agents for Hosoya/Lucas multiplicative independence, multiplicative relations, private prime powers and diagonal dominance returned no matching result. The paper-number search found [the formalization issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) and [the source PR](https://github.com/google-deepmind/formal-conjectures/pull/8156). The live Left to Solve DeepMind solved feed contained 24,856 rows, with no match for the paper number, canonical source name or Hosoya. A separate broad Open Math Agents search matched no paper-number, canonical-source or Hosoya thread.

Replay from the notebook root using the pinned environment.

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaIndependentMovingWindows)
~~~

Codex assisted with the formalization.
