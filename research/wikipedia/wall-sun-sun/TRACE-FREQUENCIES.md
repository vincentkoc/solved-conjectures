# Lucas trace frequencies at every prime-power level

Let $F_m$ and $L_m$ be the Fibonacci and Lucas numbers. For every odd prime $p$, level $k\ge0$ and index $m\ge0$, the test
\[
L_{mp^{k+1}}\equiv L_{mp^k}\pmod {p^{k+2}}
\]
passes exactly when at least one of the following holds.

* $p$ is a Wall–Sun–Sun prime in the pinned predicate, so $p^2\mid L_p-1$.
* $p=5$ and $k>0$.
* $p\mid m$ or $p\mid F_m$.

This classifies when the two traces agree to one additional power of $p$. The prime $5$ passes at every index at the higher levels. At level zero it follows the ordinary divisibility test. [All levels and the leading residue](WallLucasAllTraceLevels.lean) · [Pinned problems](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/WallSunSun.lean)

## Exact translated counts

Write $z=z(p)$ for the first positive Fibonacci index divisible in value by $p$, and $D_t=\lfloor(A+H)/t\rfloor-\lfloor A/t\rfloor$. The count of passing indices in $(A,A+H]$ is $H$ in either all-index case above. Otherwise it is
\[
 D_p+D_z-D_{\operatorname{lcm}(p,z)}.
\]
These formulas include $A=0$ and $H=0$. For $p\ne5$ and $H>0$, the absolute difference between the passing proportion and the Wall–Sun–Sun indicator is at most $1/p+1/\lfloor\log_2 p\rfloor+2/H$. Consequently this error tends to zero along every sequence with $p,H\to\infty$ and $p$ eventually an odd prime, for arbitrary varying translates and levels. The proof uses the Fibonacci rank divisibility criterion and the elementary estimate $z(p)\ge\lfloor\log_2 p\rfloor$. [Window counts and convergence](WallLucasLevelFrequencies.lean) · [Finite error](WallLucasUniformWindows.lean) · [Earlier rank formalization](https://github.com/vincentkoc/solved-conjectures/pull/399)

## The first possible nonzero residue

If $a=(L_p-1)/p$, the trace difference divided by $p^{k+1}$ is an integer with residue
\[
 mF_m F_p^k a\pmod p.
\]
It follows by taking the trace of powers of the Fibonacci companion matrix, expanding its trace polynomial at $1$, then iterating the congruence. The derivative for the horizontal index $m$ contributes $mF_m$. At a good prime the vertical multiplier $F_p$ is a unit, and its vanishing at $5$ explains the extra case in the count. The same trace calculation also gives an integer gcd identity for every odd multiplier, including composite ones. [Trace derivative](WallLucasTracePolynomials.lean) · [Normalized increments](WallLucasNormalizedIncrements.lean) · [Integer gcd](WallLucasTraceDivisibility.lean)

Samin Riasat’s Theorem 1.3 establishes a stronger exact contraction result for normalized Dickson iteration at good odd primes. The finite congruence classification here supplies the horizontal index count, permits varying levels and includes the ramified prime. Pixelstorm44’s earlier Open Math Agents work uses Lucas traces to reduce the existence problem to a factorial-index condition. Existence and infinitude of Wall–Sun–Sun primes remain open. [Riasat](https://arxiv.org/abs/2611.20650) · [Factorial-index reduction](https://github.com/lefttosolve2/open-math-agents/pull/24943) · [Related proof](https://github.com/lefttosolve2/open-math-agents/pull/25275)

## Replay

From the notebook, set `runner="$PWD/scripts/replay-research"` and run `(cd "$FC" && lake env python3 "$runner" WallLucasLevelFrequencies)` in the pinned Lean 4.33.1 environment. The independent replay rebuilt 13 modules, including both pinned sources and the signed Fibonacci rank proof. All 36 embedded axiom reports and a separate compiled inventory of 42 declarations use only propositional extensionality, classical choice and quotient soundness. The comparison elaborated the exact original infinite-set statement, the prime indicator and the filtered Lucas test.

The following comparisons elaborate after importing `WallLucasLevelFrequencies`.

```lean
import WallLucasLevelFrequencies

open WallSunSun WallSunSun.TraceCounts Finset

example : ({p : ℕ | IsWallSunSunPrime p}.Infinite) =
    (type_of% @WallSunSun.infinite_isWallSunSunPrime) := rfl

example (p k A H : ℕ) : levelHits p k A H = (Ioc A (A + H)).filter (fun m =>
    lucasNumber (m * p ^ (k + 1)) ≡ lucasNumber (m * p ^ k) [ZMOD (p : ℤ) ^ (k + 2)]) := rfl

open Classical in
example (p : ℕ) : specialIndicator p = (if IsWallSunSunPrime p then 1 else 0) := rfl

#print axioms WallSunSun.TraceCounts.all_levels
#print axioms WallSunSun.TraceCounts.exact_count
#print axioms WallSunSun.TraceCounts.original
```
