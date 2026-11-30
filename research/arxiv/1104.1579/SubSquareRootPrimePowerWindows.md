# Sub-square-root windows for Jones prime-power degrees

Put $m_t=2(2^t+1)/3$ and $P_{t,j}=m_t+x+\cdots+x^j$ for odd $t\ge3$. Let $T(X)$ be any nonnegative integer function with $T(X)/\sqrt X\to0$. For each $X$, an explicit integer-square test gives a set of parameters to omit. This set has at most one member for all sufficiently large $X$. For a proportion tending to one of primes $q\le X$, **every** odd $3\le t\le T(X)$ outside this set gives an irreducible $P_{t,q^n}$ over $\mathbb Q$ for **every** $n\ge0$. The possible omission is common to all prime bases. [Computable test](CunninghamJonesNormScales.lean) · [One-omission theorem](CunninghamJonesSquareRootWindows.lean)

There is a density-one set of scale indices where the entire window works. Write $E(k)=2^{2^k}$. For all but at most $6+5(\lfloor\log_2 N\rfloor+1)$ indices $k\le N$, the interval $(E(k),E(k+5)]$ contains no candidate norm parameter. Given any $\varepsilon>0$, for every sufficiently large such $k$ and **every** integer $E(k+4)\le X\le E(k+5)$, fewer than $\varepsilon\pi(X)$ prime bases have a reducible degree anywhere in the full parameter window. This includes every fixed power $T(X)=\lfloor X^\alpha\rfloor$ with $\alpha<1/2$. The density of scale indices is ordinary natural density in $k$. The earlier full-window result on every sample size assumes $\alpha<1/7$. [Count of suspect indices](CunninghamJonesSparseScales.lean) · [Uniform full-window theorem](CunninghamJonesSquareRootWindows.lean) · [Earlier prime-base estimate](GrowingJonesPrimePowerDegrees.md)

## Two independent obstructions

Take $U=2^{\lfloor (\log_2 X)/16\rfloor}$. For $U<t\le T$, failure in a degree $q^n$ implies either $q\mid\varphi(m_t)$ or $3v^2=2^{t+3}+11$ for some integer $v$. Testing the integer square root of $(2^{t+3}+11)/3$ finds every parameter of the latter kind. The exponential gap between two such parameters $t<u$ gives $2^{(t+1)/2}<u+3$. Thus at most one survives in the indicated interval once $X$ is sufficiently large and $T\le X$. In one dyadic block of scale indices, any two suspect indices above five are within four steps of each other. Counting by $(\lfloor\log_2 k\rfloor,k\bmod5)$ proves the bound on suspect indices. [Pell gap](JonesDyadicPellBounds.md) · [Parameter comparison](CunninghamJonesNormMask.lean) · [Sample intervals](CunninghamJonesSampleTiles.lean)

For the first obstruction, every offending prime divides the product of the totients. This product is at most $2^{T(T+1)}$. If $L$ distinct primes above $\lfloor\sqrt X\rfloor$ divide it, their squares exceed $X$ individually, giving $L\log X\le 2T(T+1)\log 2$. The Chebyshev lower bound for $\pi(X)$ makes their prime proportion at most $4T(T+1)/X$ eventually. The smaller primes contribute a vanishing proportion. The early window $t\le U\le X^{1/16}$ lies in the unconditional order-grid estimate. These three bounds work for $T=o(\sqrt X)$ without a fixed power saving in $T$. [Product and weighted count](CunninghamJonesTotientProduct.lean) · [Limiting proportion](CunninghamJonesMaskedDensity.lean)

## Scope and replay

Jones's Conjecture 4.1 prescribes the individual reducible degree $j=t$ over its stated range. The result here concerns defects in prime-power degrees across growing families. It leaves open whether all large candidate norm parameters are absent, and whether the full sub-square-root window works at every large sample size. DeepMind's two canonical declarations ask for infinitely many prime integer seeds of each prescribed exact Cunningham length. [Jones, §4](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned integer predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

Exact integer square roots for 8,191 odd parameters through 16,384 found the two norm parameters 3 and 9. An independent factorization of the totients tested the large-prime product bound on 420 threshold and parameter pairs.

Lean 4.33.1 rebuilt and independently kernel-replayed 144 notebook modules, including an audit of 52 named declarations. All 548 axiom reports used at most `propext`, `Classical.choice` and `Quot.sound`. Seven reports were axiom-free. All 282 recursively compiler-resolved Formal Conjectures sources matched the pin, including the top-level imports.

The pinned Jones declarations matched the live DeepMind file. DeepMind's three matches are the formalization issue and its two statement PRs. The eleven Open Math Agents Cunningham-chain items and the three entries among 26,500 Left to Solve records concern integer chains. The related notebook results give the exponential gap for exceptional parameters and a smaller unconditional power window. [Canonical issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Canonical statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4770) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents/pull/25441) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Dyadic Pell gap](https://github.com/vincentkoc/solved-conjectures/pull/712) · [Prime-power window](https://github.com/vincentkoc/solved-conjectures/pull/889)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesSquareRootWindows)
~~~

Codex assisted with the formalization.
