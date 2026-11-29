# The reciprocal sum over self-dividing Hosoya indices

Let $U_n=F_n+L_{n+1}=2F_n+F_{n+2}$. For every integer $a\ge0$ the series
$$
\sum_{n\ge1,\ n\mid U_n}\frac{\log^a(n+1)}{n}
$$
converges. There is no restriction on the number or size of the prime factors of $n$. The cases $1,3,27$ satisfy self-divisibility. Whether further examples occur remains open here. Every such index $n>1$ makes $U_n$ composite since $n<U_n$. The pinned DeepMind question asks whether infinitely many distinct $U_n$ are prime. [Moment theorem and reciprocal series](HosoyaSelfDivisorMoments.lean) · [Earlier classification with one unrestricted prime](OneOutsideSelfDivisors.md) · [Canonical question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean)

## A count with a large missing factor

For all sufficiently large integers $k$, uniformly for $X\ge2^{4k^2}$, at most $8X/2^k$ positive $n\le X$ have the following property. Every prime $q\ge2^{2k}$ dividing $n$ also divides $U_n$. This includes all self-dividing $n$, and it includes indices without such a large prime factor. Equivalently, outside these exceptions the quotient $n/\gcd(n,U_n)$ contains the full power of some prime $q\ge2^{2k}$ dividing $n$. Choosing $k=\lfloor\tfrac12\sqrt{\log_2 X}\rfloor$ gives an upper bound of order $X\exp(-\tfrac12\sqrt{(\log 2)\log X})$. [Finite count](HosoyaSelfDivisorDyadicCount.lean) · [Uniform bound](HosoyaSelfDivisorSparsity.lean)

An exception is either smooth up to $2^{2k}$ or has a prime at least $2^{2k}$ dividing both its index and its value. The earlier common-prime estimate with $K=2^k$, $T=K$ and $P=\lfloor X/K\rfloor+1$ bounds the second count by $13X/(6K)+P+8K^2$. Its large-prime estimate uses the Frobenius cofactor attached to the shifted Fibonacci recurrence. [Earlier counting theorem](HosoyaIndexGcdTail.lean) · [Cofactor and rank estimates](IndexCoprimeDensity.md)

For the smooth count use $t=2k$ and $s=1-1/t$. If $q\le2^t$ is prime, then $q^{-s}\le2/q$ and $q^{-s}\le3/4$. The first bound follows from $q^{1/t}\le2$ and the second from $t\ge2$ and $q\ge2$. Consequently
$$
(1-q^{-s})^{-1}\le 1+8/q\le(1-q^{-1})^{-8}.
$$
Summing $n^{-s}$ over smooth numbers gives the product on the left. Since $X\ge2^{t^2}$, Rankin's bound for the count contributes a factor $X^s\le X/2^t$. The ordinary prime Euler product through $2^t$ is $O(t)$, so its eighth power is eventually at most $2^k$ when $t=2k$. [Finite Euler-product estimate](HosoyaSmoothRankinEstimate.lean) · [Dyadic cutoff](HosoyaSmoothDyadicCutoff.lean) · [Prime Euler product](../1104.1579/CunninghamSingularSeriesGrowth.lean)

## Summing the shells

At $X=2^{j+1}$ take $k=\lfloor\sqrt j/2\rfloor$. For every fixed $b$, the factor $2^k$ eventually exceeds $(j+1)^b$. Thus the number of self-dividing indices through $2^{j+1}$ is at most $16\cdot2^j/(j+1)^b$. In the shell $[2^j,2^{j+1})$, the logarithmic weight is at most $(j+1)^a/2^j$. Taking $b=a+2$ bounds the shell sum by $16/(j+1)^2$. [Dyadic count](HosoyaSelfDivisorLogCounts.lean) · [Convergence](HosoyaSelfDivisorMoments.lean)

Alba González, Luca, Pomerance and Shparlinski prove $O(X/\log X)$ for a general nondegenerate simple-root recurrence in Theorem 1.1. Their Theorem 1.2 and Sanna’s improvements for Lucas sequences concern the normalized initial conditions $u_0=0$, $u_1=1$. Here $U_0=1$ and $U_1=4$. This proof specializes the sparse-common-prime bound previously established for the upper Hosoya diagonal. [Alba González et al.](https://math.dartmouth.edu/~carlp/nthterm.pdf) · [Sanna](https://iris.unito.it/retrieve/handle/2318/1647072/357766/onnumbersndiv.pdf) · [Earlier local classification](https://github.com/vincentkoc/solved-conjectures/pull/368)

## Verification

Lean 4.33.1 independently rebuilt and kernel-replayed 16 proof modules and a separate audit naming all eight new public theorems. All 56 axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. All 284 compiler-resolved Formal Conjectures source blobs matched `f606af160664c5a10952e9a957b100a1cd45bbeb`, including root imports. The Mathlib pin was `0df444a360eaa60ab8c11dca51a86af692955474`.

Independent modular doubling through index 400,000 found exactly $1,3,27$. A separate cofactor search checked 3,282 candidate pairs $p<q\le1{,}500{,}000$ at indices $mpq$ for $m=1,2,3,9,27$ with respective bounds $p\le12{,}000,4{,}000,3{,}000,1{,}000,400$ and $p\ge7$. The candidates passed the necessary obstruction $q\mid U_{mp}(7F_{mp}-U_{mp})$. None divided its corresponding value. These finite checks illustrate the distinction between sparseness and a complete classification.

The live DeepMind statement shared the pinned source blob `5d698657ce6cc0bce098641722c9db16e9a70ab7`. The issue and merged PR concern primality on the upper diagonal. Searches of Open Math Agents, the personal notebook and 22,852 Left to Solve entries found the earlier restricted-support classification and no matching reciprocal-moment result. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

From the notebook root, set `FC` to the pinned Formal Conjectures checkout. [Replay environment](../../README.md#replay)

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaSelfDivisorMoments)
```

Codex assisted with the formalization.
