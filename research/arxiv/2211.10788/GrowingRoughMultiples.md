# Rough Hosoya neighbors at every multiple in a growing pattern

Write $U_s=F_s+L_{s+1}$ and $V_s=F_s+L_{s-1}$ for $s\ge2$. There are absolute constants $w,c>0$ with the following property. Fix $0<\varepsilon\le1$. For every sufficiently large integer $X$, every interval $(a,a+X]$ with $a\ge0$, and every integer $1\le H\le w\sqrt{\varepsilon\log X}$, at least $\lfloor X^{1-\varepsilon}\rfloor$ base indices $n$ in that interval satisfy $24\mid n$ and
$$
\min\{\operatorname{minFac} U_{kn},\operatorname{minFac} V_{kn},
       \operatorname{minFac}(11F_{kn}^2-1)\}
>\frac{c\varepsilon^2(\log X)^2\log\log X}{H}
\qquad (1\le k\le H).
$$
Every multiplier uses the same base index. At these indices $U_{kn}V_{kn}=11F_{kn}^2-1$. The constants are uniform in $H$ and in the fixed exponent. The translate, the length and the cutoff do not involve conjectural hypotheses. [Window count](HosoyaDilateRoughWindowCounts.lean) · [Gap for all the dilates](HosoyaDilateDyadicWindows.lean) · [Product identity](NeighboringLucasFibonacciPrimes.lean)

The earlier paired window result treats one index per base. The common-return construction can handle infinitely many multiples at a smaller upper-diagonal cutoff of order $\log X\,\log\log X/(1+\log\log\log X)$. The finite pattern here permits the larger cutoff above, even at its largest width. Infinitude of prime values on the upper diagonal and existence of an additional pair of prime neighbors remain open. [Single-index paired estimate](SimultaneousRoughWindows.md) · [Common return period](RoughPrimeFactorWindows.md) · [Pinned upper prime-values question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al.](https://arxiv.org/abs/2211.10788)

## Counting forbidden residues for the dilates

At scale $h\ge2$ set $z=2^{512h}$, $B=z^{16}$ and $T=B^2$. For $8H\le B$, use the common return step at the larger cutoff $Y_0=2hT^2$ and rank threshold $T$. Sift the smaller cutoff $Y=\lfloor hT^2/H\rfloor$. If a prime $p<Y$ divides a term at the dilated parameter $ku$, a prime divisor $q>T$ of the Fibonacci rank divides $p-1$ or $p+1$. All upper hits on this progression agree modulo $q$, and reflecting the signed sequence gives the negative class for the lower neighbor. Multiplication by $k$ is invertible modulo $q$. Taking inverse images of both classes for $k=1,\dots,H$ costs at most $2H$ times the upper candidate count. [Rank and residue projection](HosoyaDilateResidueClasses.lean)

The Selberg estimate for possible primes $p$ uses progressions $q-1+qv$ and $q+1+qv$. The extra $B+1$ parameters at each $q$ allow the finite sieve to run at level $z$. The rank primes themselves start above the larger threshold $T$. After summation over dyadic bands, the two contributions are bounded using $H\lfloor Y/T\rfloor\le hT$ and $H(B+1)\le T/4$. Each signed collection excludes at most half the classes at its prime. The sum of local densities is at most $100T/h$. Consequently the inclusion–exclusion depth and interval length from the single-index proof at scale $2h$ already suffice. [Two thresholds in the dyadic sum](HosoyaDilateRankBands.lean) · [Local and total estimates](HosoyaDilateLocalMass.lean) · [Parameter survivor](HosoyaDilateParameterSurvivors.lean)

The index gap at scale $2h$ has logarithm at most $10^9T$. Take $h$ so that this budget fits inside $\varepsilon\log X$. Consecutive values of $T$ differ by a fixed factor $2^{16384}$, giving $T$ bounded above and below by absolute constants times $\varepsilon\log X$. This permits $H$ up to order $\sqrt{\varepsilon\log X}$ and a cutoff proportional to $hT^2/H$. Disjoint gap-length blocks give the stated number of base indices. [Scale choice](HosoyaDilateBudgetScale.lean) · [Width and cutoff](HosoyaDilateRoughTradeoff.lean)

## Verification

A separate computation formed the complete two-progression candidate sets and the inverse residue classes for pattern lengths 2, 3, 7 and 8. It checked four translated blocks of 1,000 base parameters at each of these smaller test scales. Every projected survivor passed a full-rank test on both neighbors at every multiple. At width eight, with rank cutoff 100, padding 10 and prime cutoff 2,500, the four projected sets had sizes 13, 12, 3 and 7. Direct full-rank tests gave 120, 121, 121 and 133. At five additional base parameters per scale, fast doubling independently checked exactly which primes divided at least one product.

Lean 4.33.1 and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474` rebuilt 38 proof modules and a separate named-audit module from frozen sources. The independent kernel replay checked all 39 modules. The 129 axiom reports covered all 15 new theorems and used only `propext`, `Classical.choice` and `Quot.sound`. All 284 compiler-resolved Formal Conjectures source files, including umbrella modules, matched `f606af160664c5a10952e9a957b100a1cd45bbeb`.

The live DeepMind source matched pinned blob `5d698657ce6cc0bce098641722c9db16e9a70ab7`. Both linked DeepMind records concern the statement of upper-diagonal prime-value infinitude. Searches of open and closed DeepMind and Open Math Agents issues and PRs found no growing simultaneous roughness result. Left to Solve returned no matching entry in 24,228 DeepMind records. The earlier personal result covers a single base index in each window. [Statement issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Single-index result](https://github.com/vincentkoc/solved-conjectures/pull/740) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

From the notebook root, set FC to the pinned Formal Conjectures checkout. [Replay environment](../../README.md#replay)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaDilateRoughWindowCounts)
~~~

Codex assisted with the formalization.
