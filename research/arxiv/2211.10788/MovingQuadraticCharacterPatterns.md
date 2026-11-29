# Quadratic character patterns in moving Lucas–Fibonacci windows

Write $U_j=F_j+L_{j+1}$ and $V_j=F_j+L_{j-1}$. Fix an interval of $N$ consecutive starting counters and put $r=\lfloor\log_2N\rfloor$, $H=\lfloor\sqrt r/16\rfloor$ and $Y=\lfloor r/16\rfloor$. If $r\ge25600$, all but at most $\lfloor\sqrt N\rfloor$ starting counters $n$ have the following property. Select any set $T$ of labelled sites from the two diagonals at physical indices $n+2,\ldots,n+H+2$. Prescribe a sign for each site. In every reduced class modulo any $1\le m\le Y$, the proportion of primes $p$ with all the prescribed Legendre symbols is $2^{-|T|}$ in the limit. The proportion among all primes is $1/(2^{|T|}\varphi(m))$. Both are ordinary prime counts up to $x$ as $x\to\infty$, for each fixed window, subset and progression. [Prime density theorems](HosoyaOrdinaryWindowCharacters.lean.in) · [Moving windows](HosoyaMovingCharacterWindows.lean) · [Index convention](LucasFibonacciToralGaps.lean)

DeepMind asks whether infinitely many primes equal $U_j$. Here $p$ is the auxiliary prime used to test the quadratic characters of the selected values. The answer to the prime-values question remains open. Even the character proportions can fail at a specified small counter: $U_4=14$ and $V_4=7$ have equal symbols at every prime $p\equiv1\bmod 8$. [Pinned question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching, Flórez, Luca, Mukherjee and Saunders](https://arxiv.org/abs/2211.10788)

## Proof

A good window supplies, for each site, an odd prime $q>Y$ of odd valuation that divides no other selected value. In the units modulo $D=4m\prod_{v\in T}v$, a Chinese remainder construction fixes the progression and changes the character sign at one selected site. Multiplication by that unit pairs cells that differ at that sign. All $2^{|T|}$ sign vectors therefore occur equally often among the units in the progression. The earlier square-class bound supplies the stated uniform exceptional count. [Isolated primes](HosoyaOddIsolation.lean) · [Local unit](HosoyaWindowValuationUnit.lean) · [Counting sign cells](HosoyaBalancedSignCells.lean) · [Application to the progression](HosoyaPrivateCharacterClasses.lean)

The checked prime number theorem in fixed arithmetic progressions converts the unit counts into prime frequencies. Dividing by the frequency of the original reduced class gives the relative version. The finite primes dividing the chosen modulus have no effect on either limit. [Ordinary prime counts](HosoyaCharacterPrimeFrequency.lean) · [Relative counts](HosoyaAuxiliaryPrimeProportions.lean) · [Pinned progression adapter](../theta-sum/NATURAL-PRIME-MEAN.md) · [Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean)

## Verification

Direct enumeration gave 162 reduced residue classes for each of the four sign vectors of $(37,19)$ on $3\bmod8$, and 792 for each of the eight sign vectors of $(23,12,19)$ on $2\bmod5$. For $(14,7)$ on $1\bmod8$, only the two equal-sign vectors occur, with three classes each.

Lean 4.33.1 rebuilt 53 notebook modules and a separate audit module from frozen sources. All 54 passed independent kernel replay. All 352 axiom reports, including the 19 new theorems and `WeakPNT_AP`, used only `propext`, `Classical.choice` and `Quot.sound`. All 283 recursively compiler-resolved Formal Conjectures sources, including their umbrella modules, matched `f606af160664c5a10952e9a957b100a1cd45bbeb` with Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The 15 external source files matched the pinned PrimeNumberTheoremAnd and LeanArchitect blobs. Two unrelated Fourier lemmas in the upstream Wiener file contain placeholders outside the dependency closure of the prime number theorem used here.

The live DeepMind source matched its pinned blob `5d698657ce6cc0bce098641722c9db16e9a70ab7`. Searches of the DeepMind and Open Math Agents issues and PRs and the Left to Solve solved feed found no matching theorem. The earlier notebook result on joint quadratic, cubic and quartic tests concerns divisors of the recurrence. The moving-window theorem prescribes the Legendre symbols of many actual sequence values and counts auxiliary primes in a chosen residue class. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Canonical source PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Joint divisor densities](https://github.com/vincentkoc/solved-conjectures/pull/513)

From the notebook root, run the following in the pinned environment. The script checks the 15 external source hashes as a single manifest and extracts the checked progression adapter from the linked notebook note. Its optional `--sources DIR` reads the same 15 sources from a local module root. [Replay script](replay-hosoya-window-characters)

~~~sh
runner="$PWD/research/arxiv/2211.10788/replay-hosoya-window-characters"
(cd "$FC" && lake env python3 "$runner")
~~~

Codex assisted with the formalization.