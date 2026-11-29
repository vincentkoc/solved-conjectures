# Large least prime factors in every upper Hosoya window

Put $U_n=F_n+L_{n+1}=2F_n+F_{n+2}$. Fix $0<\varepsilon\le1$. There is a constant $c_\varepsilon>0$ such that for every sufficiently large integer $X$ and every $a\ge0$, at least $\lfloor X^{1-\varepsilon}\rfloor$ indices $a<n\le a+X$ satisfy
$$
\operatorname{minFac}(U_n)>c_\varepsilon
\frac{\log X\,\log\log X}{1+\log\log\log X}.
$$
Here $\operatorname{minFac}$ is the least prime factor, and $U_n>1$ at every index counted. For each $X$, one arithmetic progression of multiples supplies the lower bound in every translate. The argument is unconditional. DeepMind asks whether infinitely many distinct values of $U_n$ are prime. A term satisfying this estimate can still be composite. [Interval count](HosoyaRoughWindowCount.lean) · [Progression and scale](HosoyaRoughPrimeWindows.lean) · [Pinned definition and question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Original question](https://arxiv.org/abs/2211.10788)

## A short common return period

For every integer $y\ge 2^{128}$ the proof constructs $M>0$ with
$$
\log M\,\log y \le C y(1+\log\log y)
$$
such that every $U_n$ at a multiple of $M$ avoids every prime through $y$. For $p>5$, the sequence modulo $p$ returns to $U_0=1$ at multiples of $p^2-1$. Suppose $p-1$ and $p+1$ both divide $L$. Then $p^2-1$ divides $L^2$. The period 120 modulo 30 handles the remaining primes, so take $M=120L^2$. [Compressed period](HosoyaCompressedReturn.lean) · [Return congruences](HosoyaRoughReturnClass.lean) · [Finite-field period](LucasFibonacciPrimeIndices.lean)

To construct $L$, take $Z=2^{64h}$, $K=h^2$, $T=\lfloor Z/K\rfloor+1$ and $z=2^h$ for $h\ge2$. The small-prime part contains the largest power of each prime $q\le T$ through $Z$. A larger prime dividing $p\pm1\le Z$ occurs to exponent one, since $T^2\ge Z$. Its cofactor $k$ is at most $K$. For each such $k$, include every prime $T<q\le Z/k$ for which $kq-1$ or $kq+1$ is prime. This covers both shifts while allowing repeated factors in the product. [Divisibility](HosoyaShiftedPrimeMultiple.lean) · [Product bound](HosoyaRoughPeriodProduct.lean)

A two-residue upper-bound sieve bounds the count for each $k$, after multiplication by $\log^2(z+1)$, by $300 w_K(k)(\lfloor Z/k\rfloor+1)$, where $w_K(k)=\prod_{p\le K,\ p\mid k}(1+8/p)$ over primes. Expand the product over subsets of primes and sum $1/k$ over the multiples of each subset product. This gives $\sum_{k=1}^K w_K(k)/k\le A(1+\log K)$, with $A=\exp(8\sum_{n\ge1}n^{-2})$. Combining the small-prime and large-prime contributions gives $h\log M\le 10^6(1+A)Z(1+\log h)$. Choosing the first dyadic scale $Z>y$ gives the displayed period estimate. Inverting it yields $M\le X^\varepsilon$, so every interval of length $X$ contains at least $\lfloor X/M\rfloor$ suitable indices. [Prime-pair sieve](HosoyaShiftedPrimePairSieve.lean) · [Cofactor bound](HosoyaRoughCofactorCount.lean) · [Harmonic average](HosoyaRoughHarmonicWeight.lean) · [Summed sieve](HosoyaRoughTotalSieve.lean) · [Dyadic estimate](HosoyaRoughDyadicPeriods.lean)

Kalmynin gave the large-prime cofactor argument at this logarithmic order for the least common multiple of $p-1$. The analogous question for $p^2-1$ had also been posed explicitly. Here both signs enter one Lean proof with a common return to the canonical sequence. The notebook's earlier results bound prime-value counts from above, construct blocks of composite terms, and compute index–value gcd densities. [Kalmynin's argument](https://mathoverflow.net/a/404135) · [Earlier question](https://math.stackexchange.com/questions/885382/upper-bound-on-textlcm-p-leq-x-p2-1) · [Bordignon and Simpson Lee on upper-bound sieves](https://arxiv.org/abs/2211.11012) · [Mean factor counts](https://github.com/vincentkoc/solved-conjectures/pull/361) · [Composite blocks](https://github.com/vincentkoc/solved-conjectures/pull/71) · [Gcd densities](https://github.com/vincentkoc/solved-conjectures/pull/399)

## Verification

Lean 4.33.1 rebuilt and independently kernel-replayed 17 proof modules and a separate audit of all 16 new public theorems. All 57 axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. The 284 recursively resolved Formal Conjectures source blobs, including umbrella files, matched `f606af160664c5a10952e9a957b100a1cd45bbeb` with Mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. An independent integer implementation checked 2,719 shifted-factor divisibilities at cutoffs 64, 400, 1,000 and 10,000. Fast doubling verified 4,479 upper-value congruences at three positive multiples of the constructed periods.

The live DeepMind source matched pinned blob `5d698657ce6cc0bce098641722c9db16e9a70ab7`. Searches of open and closed DeepMind and Open Math Agents issues and PRs, the personal notebook, and 23,077 Left to Solve records found the canonical statement and the related notebook results above. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

From the notebook root, set `FC` to the pinned Formal Conjectures checkout. [Replay environment](../../README.md#replay)

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaRoughWindowCount)
```

Codex assisted with the formalization.
