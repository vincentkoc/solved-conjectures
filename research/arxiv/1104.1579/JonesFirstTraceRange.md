# Irreducibility in the first trace range of Jones polynomials

Let $q=(2^t+1)/3$, $m=2q$, and $P_{m,j}(X)=m+X+\cdots+X^j$. Suppose $t\ge9$ is odd and $q$ is a prime power. For every $j\ge1$ with
$$
3(j+1)<(t+1)(m-1),
$$
$P_{m,j}$ is irreducible over $\mathbb Q$ exactly when $j\ne t$. The exceptional polynomial has root $-2$. At $t=43$, the theorem covers every degree from 1 through **86,006,242,883,805**. The earlier exponential-range theorem covered degrees through 8,669 at this parameter. [General theorem](CunninghamJonesFirstTraceRange.lean) · [Parameter 43](CunninghamJonesFortyThreeTraceRange.lean) · [Previous range](JonesFactorTrace.md)

## Why the degree range grows

Let $A$ be a monic integral divisor of $P_{m,j}$ with degree $e$ and constant coefficient $c$. At any complex root $z$ of $A$, one has $|z|>1$ and $(m-1)(1-z)=z^{j+1}-1$. Taking absolute values and multiplying over the roots with multiplicities gives
$$
(m-1)^e|A(1)|\le 2^e |c|^{j+1}.
$$
When $c=2$ and $t\ge3$ is odd, this gives $(t-2)e\le j+1$. [Product estimate at one](CunninghamJonesFactorAtOne.lean) · [Degree ceiling](CunninghamJonesFactorDegreeCeiling.lean)

Write $a$ for the coefficient of degree $e-1$ when $e>0$. Each of $|A(1)|$ and $|A(-1)|$ is a positive integer. The arithmetic–geometric mean inequality gives $\sum_z |1-z|^2\ge e$ and $\sum_z |-1-z|^2\ge e$. Also, $\sum_z(|z|^2-1)\le\prod_z |z|^2-1=c^2-1$ because every summand on the left is nonnegative. Expanding both squared distances and using the sum of the roots gives $2|a|\le e+c^2-1$. [Trace estimate](CunninghamJonesTraceEnergy.lean)

Every positive-degree monic factor with $c=2$ forces $j+1=(t+1)k$. The existing trace congruence gives $e+a\equiv3k\bmod(m-1)$. The new trace estimate gives $e+a\ge0$ (in degree one, $a=2$). Therefore $3k<m-1$ forces $3k\le e+a$. The same estimate now yields $2k\le e+1$. If $k\ge2$ and $t\ge9$, then $(t-2)(2k-1)>(t+1)k$, contradicting the degree ceiling. Thus $k=1$ and $j=t$. This exclusion of constant-two factors holds for every odd $t\ge9$. The prime-power hypothesis enters when passing from reducibility to a factor with constant two. [Factor exclusion](CunninghamJonesFirstTraceRange.lean) · [Trace congruence](CunninghamJonesFactorTrace.lean) · [Factor split](CunninghamJonesComplementaryOrders.lean)

## Scope and verification

Jones's polynomial Conjecture 4.1 asks for all degrees of its polynomial family. Here the range is finite for each parameter and the full irreducibility equivalence assumes a prime-power odd part. The pinned DeepMind file instead asks for infinitely many exact-length chains of integer primes of either kind. Those infinitude questions remain open here. [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [DeepMind source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

With Lean 4.33.1, Mathlib at 0df444a360eaa60ab8c11dca51a86af692955474 and Formal Conjectures at f606af160664c5a10952e9a957b100a1cd45bbeb, run

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesFortyThreeTraceRange)
~~~

A fresh source build and independent kernel replay covered ten proof modules and a separate audit naming all seven new public theorems. All 40 axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. The 282 compiler-resolved Formal Conjectures source blobs matched the pin. At $t=43$, a Lucas certificate proves $q=2932031007403$ prime. Direct integer arithmetic gives $44(m-1)=258018728651420$ and verifies that increasing the displayed cutoff by one violates the strict bound.

On November 29, 2026, the live DeepMind source matched the pinned blob 8382591fd9ff1deabdb3cede17fc00dfcb2e73e3. The issue and two PRs concern integer chains. Three of 22,563 Left to Solve records matched the chain identifiers, all reductions of the integer statements. Searches of Open Math Agents and the personal notebook located the earlier trace and complementary-order results and no matching bound. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [DeepMind PR](https://github.com/google-deepmind/formal-conjectures/pull/4765) · [Parallel PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Earlier trace result](https://github.com/vincentkoc/solved-conjectures/pull/135) · [Complementary orders](https://github.com/vincentkoc/solved-conjectures/pull/142) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

Codex assisted with the formalization.
