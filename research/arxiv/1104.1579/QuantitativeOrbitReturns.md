# Lower counts for exact Cunningham prime-return patterns

For every $m$ there are integers $k,E$ with the following property. Choose either Cunningham recurrence and a set $A\subseteq\{0,\ldots,D\}$ with at least $k$ allowed positions. One fixed subset $U\subseteq A$ has more than $m$ elements and occurs as the **exact** set of prime positions through $D$ for at least
$$
 \frac{\gamma X}{(1+\log(3X))^E}
$$
distinct centers $x\in(X,2X]$ in arbitrarily large dyadic windows. The positive constant $\gamma$ can depend on the sign, $A$, and $D$. The first-kind orbit consists of $2^ix-1$ and the second-kind orbit of $2^ix+1$. The center $x$ is at least three. Positions outside $U$ through $D$ are composite. Gaps inside $U$ are allowed. [Orbit declaration](CunninghamQuantitativeOrbitReturns.lean.in) · [Qualitative return result](UnequalSlopePrimeReturns.md)

For a fixed admissible family $a_i n+c_i$ of $k$ forms with positive slopes, nonnegative intercepts and pairwise nonzero determinants, the parameter count with more than $m$ prime coordinates has the same lower bound in **every** sufficiently large window $(N,2N]$. One may use $E=2(k+1)+4k+2^{4k}$. The exponent is much larger than the exponent in Maynard's general counting theorem. The present consequence uses a second moment for the affine weights and an ordinary prime-counting Bombieri–Vinogradov estimate. [Affine count](CunninghamUnequalSlopeCounts.lean.in) · [Maynard, *Dense clusters of primes in subsets*, Theorem 3.4](https://arxiv.org/pdf/1405.2593) · [Earlier translate count](QuantitativeIsolatedClusters.md)

## From the moment bound to exact sites

For each parameter, the weight is the square of the sum of the Maynard coefficients over the divisor vectors of the affine values. Its square is bounded by the fourth power of the largest coefficient times $\sum_i\tau(a_i n+c_i)^{4k}$. Each positive slope embeds the dyadic parameter interval into an interval of length $O_{a,c}(N)$. The integer divisor-moment bound applies to this larger interval. Combining it with the smooth coefficient estimate gives an upper bound $C N(1+\log(3N))^{4k+2^{4k}}$ for the weight second moment. [Affine divisor moments](CunninghamAffineDivisorMoments.lean.in) · [Smooth coefficients](CunninghamAffineSmoothSecondMoment.lean.in)

Transfer the positive score of a reference tuple to the affine family. The total weight of the parameters giving more than $m$ primes must account for a positive proportion of the normalized margin after the prime-distribution errors. Cauchy–Schwarz then gives the lower count. To prescribe orbits, a congruence forces all forbidden positions composite. The map $n\mapsto Wn+B$ takes distinct successful parameters to distinct centers in $(WN+B,2(WN+B)]$. There are at most $2^{|A|}$ exact patterns. In each large parameter window some pattern captures at least the average share, and one pattern does so along unboundedly many windows. [Rich-parameter mass](CunninghamAffineRichWeight.lean.in) · [Window transport](CunninghamAffinePatternWindows.lean.in) · [Congruence construction](CunninghamReturnProgressions.lean)

The pinned Jones questions require prime values at every position of an initial segment and a nonprime next term. The count above allows the prime pattern to be selected from $A$ and leaves the fixed exact-chain infinitude questions open. [Canonical predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Jones](https://arxiv.org/abs/1104.1579)

## Verification

For $D=5$ and $A=\{0,2,5\}$, impose divisibility at positions $1,3,4$ by $13,19,29$. The resulting center classes modulo $7163$ include $3413$ for the first sign and $3750$ for the second. Among parameters $1024<n\le2048$, 30 and 26 gave at least two prime sites. The exact pattern $\{0,2\}$ occurred 14 and 11 times respectively. A separate computation of 1,152 signed divisor-vector weights agreed with direct enumeration and the fourth-power bound. These examples check finite identities and mask behavior.

Lean 4.33.1 rebuilt 42 proof modules plus a separate declaration audit. All 43 passed independent kernel replay. The 79 axiom reports covered all 14 new public theorems and used only `propext`, `Classical.choice` and `Quot.sound`. All 282 compiler-resolved Formal Conjectures sources, including the umbrella modules, matched `f606af160664c5a10952e9a957b100a1cd45bbeb`. The 190 PrimeGapsLib sources and 916 Bombieri–Vinogradov sources matched the previously replayed external manifests.

The pinned and live DeepMind statement agreed at blob `8382591fd9ff1deabdb3cede17fc00dfcb2e73e3`. The pre-proposal check found the statement issue and two formalization PRs. The 24,734-record LTS list contained three entries for other Cunningham variants. Searches of OMA and PrimeGapsLib returned no matching quantitative affine-return theorem. The earlier notebook result proves confined prime clusters. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Earlier notebook result](https://github.com/vincentkoc/solved-conjectures/pull/287) · [OMA](https://github.com/lefttosolve2/open-math-agents) · [LTS](https://lefttosolve.com/api/solved?source=deepmind)

Set the pinned external paths as in the earlier isolated-gap replay, then select the quantitative affine endpoint. [External pins and environment](BoundedConsecutiveIsolatedGap.md#sources-and-replay)

~~~sh
runner="$PWD/research/arxiv/1104.1579/replay-maynard-isolated-gap"
(cd "$FC" && lake env python3 "$runner" --affine-counts)
~~~

Codex assisted with the formalization.
