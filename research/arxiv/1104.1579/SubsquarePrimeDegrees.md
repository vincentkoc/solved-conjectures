# Almost all prime degrees below a sub-log-square cutoff

Set $m_t=2(2^t+1)/3$ for odd $t\ge3$, and $P_{t,q}(X)=m_t+X+\cdots+X^q$. Fix any function $H:\mathbb N\to\mathbb N$ satisfying $H(t)/\lfloor\log_2t\rfloor^2\to0$. There is a set $G$ of odd primes, of relative natural density one among primes, such that for a set of relative natural density one among odd parameters $t\ge3$,
\[
  P_{t,q}\text{ is irreducible over }\mathbb Q
  \quad\text{for every }q\in G\text{ with }q\le H(t).
\]
The prime set may depend on $H$ and is fixed across all parameters. The parameter set works for all its displayed degrees simultaneously. The cutoff may oscillate. The theorem applies, for instance, to $H(t)=\lfloor(\log_2 t)^{2-\varepsilon}\rfloor$ for $0<\varepsilon<2$. [Sub-log-square theorem](CunninghamJonesSubsquarePrimeDegrees.lean) · [Construction of the degree set](CunninghamJonesMovingOrderThreshold.lean)

## The order criterion

For any integer-valued $L(q)\to\infty$, take odd primes satisfying $q\le(L(q)\operatorname{ord}_q(2))^2$. These primes have relative density one. If $S$ is any set of odd primes $q\ge2^n$ with order at most $D$, their product divides $\prod_{i=1}^D(2^i-1)$. Comparing powers of two gives $n|S|\le D^2$. Applying this in $[2^n,4^n]$ and using Chebyshev’s lower bound for $\pi(4^n)$ proves the density assertion. This elementary estimate concerns a classical multiplicative-order problem. [Weighted count](CunninghamJonesShortBinaryOrders.lean) · [Prime density](CunninghamJonesFullDensityDegrees.lean) · [Erdős and Murty](https://doi.org/10.1090/crmp/019/10)

The dyadic model reduces to $X(X^q-1)$ over $\mathbb F_2$. Its cyclotomic factor $\Phi_q$ contributes $(q-1)/\operatorname{ord}_q(2)$ factors. For a selected prime put $b=(\lfloor\sqrt q\rfloor+1)L(q)$. The number of distinct local factors is at most $2+b$. The finite packing bound counts at most $96(\lfloor\log_2 T\rfloor+1)(k+2)^8\,2^k$ reducible pairs through parameter $T$ with cost $b\le k$. It follows that almost all odd $t$ pass every selected prime degree with $(b+2)^{12}2^b\le t$. For a prescribed $H$, choosing $L$ to grow sufficiently slowly puts every selected $q\le H(t)$ in this window. [Local factors](CunninghamJonesPrimeLayerBudget.lean) · [Finite packing](CunninghamJonesTypicalPrimePacking.lean) · [Explicit parameter window](CunninghamJonesPrimeDegreePopulation.lean)

For $L(q)=1+\lfloor\log_2\lfloor\log_2q\rfloor\rfloor$, the criterion selected 53 of 54 primes through 256, 563 of 564 through 4,096 and 6,538 of 6,542 through 65,536. Direct Berlekamp nullities agreed with the predicted binary factor count for the first 25 odd primes. The elementary weighted bound also held in all 273 sampled bands.

Jones’s Conjecture 4.1 predicts exactly the exceptional degree $q=t$ for the specified parameter and degree range. The theorem above establishes irreducibility on two density-one sets below a moving cutoff. Jones’s full polynomial conjecture and the pinned DeepMind integer prime-chain conjectures remain open. Earlier notebook bounds treat all degrees in a shorter window and prime powers under a maximal-order hypothesis modulo the prime square. A separate prime-base theorem takes $q\le X$ and controls parameters $t\le X^\alpha$ for $\alpha<1/7$. Here the degrees are small relative to the parameter and the degree set is independent of the sampling height. [Earlier prime-base range](https://github.com/vincentkoc/solved-conjectures/pull/889) [Jones, §4](https://arxiv.org/pdf/1104.1579#page=7) · [Canonical integer predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

The independent Lean 4.33.1 replay rebuilt and kernel-checked 47 notebook modules. All 282 recursively resolved Formal Conjectures sources matched the pinned Git blobs. The replay recorded 159 axiom reports covering all 51 names in the declaration audit. Three reports were axiom-free and the others used only `propext`, `Classical.choice`, and `Quot.sound`. The audit imported both upstream exact-chain declarations. The live DeepMind file matched the pin. The Left to Solve entries concern chain predicates and their reductions. Searches of Open Math Agents and the personal notebook found no matching simultaneous sub-log-square prime-degree theorem. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesSubsquarePrimeDegrees)
~~~

Codex assisted with the formalization.
