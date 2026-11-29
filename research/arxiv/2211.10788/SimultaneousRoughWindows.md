# Simultaneously large least prime factors on the two Hosoya diagonals

Write $U_n=F_n+L_{n+1}$ and $V_n=F_n+L_{n-1}$ for $n\ge2$. There is an absolute $c>0$ such that, for every fixed $0<\varepsilon\le1$, every sufficiently large integer $X$, and every $a\ge0$, at least $\lfloor X^{1-\varepsilon}\rfloor$ indices $a<n\le a+X$ satisfy
$$
24\mid n,\qquad
\min\bigl(\operatorname{minFac}(U_n),\operatorname{minFac}(V_n)\bigr)>
 c\varepsilon^2(\log X)^2\log\log X.
$$
The product $11F_n^2-1=U_nV_n$ satisfies the same least-prime-factor bound at all of these indices. The cutoff applies to both neighbors at once, with the same constant for every fixed exponent. The earlier upper-diagonal estimate had order $\log X\log\log X/(1+\log\log\log X)$. [Window count](HosoyaRoughNeighborWindowCounts.lean) · [Product identity](NeighboringLucasFibonacciPrimes.lean) · [Earlier upper-diagonal estimate](https://github.com/vincentkoc/solved-conjectures/pull/721)

More generally, for every sufficiently large cutoff $y$ there is a positive integer $G$ with $(\log G)^2\log y\le C y$, for an absolute $C$. Every block of $G$ indices contains a multiple of 24 at which $U_n$, $V_n$ and their product have least prime factor greater than $y$. Every translated length-$X$ interval therefore contains at least $\lfloor X/G\rfloor$ such indices. [Arbitrary cutoffs](HosoyaRoughGapInterpolation.lean) · [Counting disjoint blocks](HosoyaRoughNeighborWindowCounts.lean)

## The two neighboring hits

For an integer $h\ge2$, take $z=2^{512h}$, $R=z^{16}$ and $Y=hR^2$. Use the progression of multiples of
$$
M=24\prod_{q\le R,\ q\text{ prime}} q^{\lfloor\log_qY\rfloor}.
$$
Suppose a prime $p<Y$ divides an upper value $U_{Mt}$. All upper hits lie in one class modulo the Fibonacci rank $r$, with $0<r\le p+1$. If $r\mid M$, that class would include index zero, where $U_0=1$. Hence some prime $q>R$ divides $r$ and is coprime to $M$. In particular $p>5$. The upper period $p^2-1$ is a multiple of $r$, so $q\mid p-1$ or $q\mid p+1$. All parameters where $p$ divides $U_{Mt}$ agree modulo this $q$. [Small rank powers](HosoyaRoughSmoothRanks.lean) · [Projection to a prime modulus](HosoyaRoughUpperRankProjection.lean) · [Single-class theorem](HosoyaPrimeParameterClasses.lean)

The signed upper sequence at $-n$ equals $V_n$ up to sign. Its periodicity carries a lower hit at $Mt$ to an upper hit at $Mu$ with $u\equiv-t\pmod r$. Thus excluding both a chosen upper residue and its negative suffices. For each candidate prime the construction uses its first upper hit on the progression, with zero as a default if it has none. This can exclude extra parameters. [Signed projection](HosoyaRoughNeighborRankProjection.lean) · [Bilateral identity](LucasFibonacciCongruenceClosure.lean)

## Counting the excluded classes

For a prime $q>R$, use the two progressions $q-1+qk$ and $q+1+qk$ with $0\le k<\lfloor Y/q\rfloor+R+1$. They cover both possible signs and supply enough parameters for the finite sieve at level $z$. The notebook's one-residue Selberg bound gives at most $24(\lfloor Y/q\rfloor+R+1)/\log(z+1)$ candidate primes. The same bound with step one gives at most $12W/\log(z+1)$ primes in $(W,2W]$ for $W\ge R$. [Progression and band estimates](HosoyaRoughAffinePrimeCounts.lean) · [Finite affine Selberg sieve](../1104.1579/CunninghamSelbergSieve.lean)

Multiplying the two estimates on each dyadic band and weighting by $1/q$ gives at most $288(\lfloor Y/W\rfloor+R+1)/\log^2(z+1)$. The quotients telescope on doubling $W$. Each prime has at most $q/4$ upper candidate residues, and the sum of the upper candidate counts divided by $q$ is at most $100R/h$. Including negatives leaves local densities at most $1/2$ and total density at most $200R/h$. [Dyadic summation](HosoyaRoughRankPrimeMass.lean) · [Local and total bounds](HosoyaRoughRankSieveScale.lean)

Odd-order inclusion–exclusion with depth proportional to $R/h$ gives a positive survivor in every translated parameter block of the chosen length. The product of local survival probabilities is bounded below by the exponential of minus twice the total density. The finite CRT error grows by at most a power of $Y$ per level. Since $\log Y=O(h)$, the logarithm of the required block length is $O(R)$. The step itself satisfies $\log M\le1300R$. The verified index gap at the dyadic cutoff has logarithm at most $10^9R$. Interpolating between consecutive cutoffs gives the stated gap law. [Finite lower sieve](HosoyaRoughLocalSieve.lean) · [Translated parameters](HosoyaRoughTranslatedParameters.lean) · [Return-step estimate](HosoyaRoughReturnStepBound.lean) · [Gap cost](HosoyaRoughGapCost.lean) · [Both diagonals and their product](HosoyaRoughPairedDyadicGaps.lean) · [Underlying finite CRT bound](../../erdos/478/Erdos478SievedIntervals.lean)

## Scope and verification

DeepMind asks whether infinitely many distinct values of $U_n=2F_n+F_{n+2}$ are prime. For the neighboring-pair question, at a positive multiple of 24 beyond index 6 both neighbors are prime exactly when $11F_n^2-1$ is semiprime. The theorem bounds its least prime factor. Infinitude of upper prime values and existence of an additional neighboring prime pair remain open. Browning and Verzobio's Corollary 1.6 concerns ordinary Fibonacci numbers in initial intervals. The upper Hosoya sequence has $U_1=4$ and $U_2=5$, so it fails the divisibility relation at these indices. [Pinned upper definition and target](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching, Flórez, Luca, Mukherjee and Saunders](https://arxiv.org/abs/2211.10788) · [Semiprime criterion](NeighboringPrimePairs.md) · [Browning and Verzobio](https://doi.org/10.1112/mtk.12269)

Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` rebuilt 31 proof modules and a separate named-audit module from frozen sources. The independent kernel replay checked all 32 modules. The 129 axiom reports covered all 25 new theorems and used only `propext`, `Classical.choice` and `Quot.sound`. All 284 compiler-resolved Formal Conjectures source files, including umbrella modules, matched `f606af160664c5a10952e9a957b100a1cd45bbeb`.

The pinned and live DeepMind upper prime-values files shared blob `5d698657ce6cc0bce098641722c9db16e9a70ab7`. The DeepMind issue and source PR concern primes equal to whole upper values. The preceding notebook theorem bounds least prime factors on the upper diagonal alone. Searches of open and closed DeepMind and Open Math Agents issues and PRs found no matching paired-window result. The Left to Solve DeepMind index returned no matching entry among 24,034 records. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Source PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Upper-only estimate](https://github.com/vincentkoc/solved-conjectures/pull/721) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)

At smaller test parameters $(R,Y,z)=(8,128,2),(16,512,3),(32,2048,5)$, an independent computation constructed the full two-progression candidate sets and the signed forbidden classes, including the default residue. It checked four translated blocks of 1,000 parameters at each scale. Every surviving parameter had both neighbors free of primes below $Y$. For the largest test, the projected counts were 80, 72, 75 and 100, while direct full-rank classes gave 734, 731, 732 and 731. Five separate parameters at each scale were also checked prime by prime by fast doubling. These finite tests exercise the arithmetic projection at practical sizes.

From the notebook root, set `FC` to the pinned Formal Conjectures checkout. [Replay environment](../../README.md#replay)

```sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaRoughNeighborWindowCounts)
```

Codex assisted with the formalization.
