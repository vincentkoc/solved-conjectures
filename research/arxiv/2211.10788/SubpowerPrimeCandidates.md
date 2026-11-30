# Polynomial prime tests leave subpolynomially many Lucas–Fibonacci candidates

Fix any $\alpha>0$. In every translated interval $[A,A+X)$ of nonnegative integers, the prime tests through $\lfloor X^\alpha\rfloor$ leave $o(X^\delta)$ candidates for **every** $\delta>0$, uniformly in $A$. A candidate $y$ passes if for every testing prime $p$ there exists an index $j$ with $U_j\equiv y\bmod p$, where $U_j=2F_j+F_{j+2}$. The index can change with the prime. The canonical question asks whether infinitely many actual sequence values are prime and remains open. [Uniform candidate bound](HosoyaSubpowerPrimeCandidates.lean) · [Local test](HosoyaPrimeCandidateFilter.lean) · [Pinned sequence and conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al., Question 1](https://arxiv.org/pdf/2211.10788)

More generally, for each testing prime one may choose any one recurrence $f_p(n+2)=f_p(n)+f_p(n+1)$ over $\mathbb F_p$. The same uniform bound holds for the number of integers in the interval that all chosen recurrences attain locally, with arbitrary starting pairs and with no compatibility required between primes. Taking all $f_p$ to be reductions of $U$ gives the sequence result. The earlier polylogarithmic cutoff yields a power saving using only the simultaneous Pell obstruction. [Earlier testing range](PolylogPrimeCandidateTests.md)

## Proof

Write $r_p$ for the Fibonacci rank of apparition. After $r_p$ steps the recurrence matrix becomes a scalar matrix. Cassini's identity gives fourth power one for that scalar, so every starting pair has period dividing $4r_p$. Thus an arbitrary recurrence modulo $p>11$ occupies at most $g_p=4r_p$ residues. Use $g_p=p$ at the remaining primes. If $I_p$ denotes the coindex of $r_p$ in the appropriate group of size $p\pm1$, then $g_p I_p\le8p$ for $p>11$. [Recurrence period](HosoyaRankResidueCapacity.lean) · [Occupied residue classes](HosoyaRecurrentResidueClasses.lean)

For each odd $d$, the prime sum of $\varphi(d)\log p/p$ over $p>11$ with $d\mid I_p$, divided by $\log Q$ at cutoff $Q$, tends to $1/d$. This follows from the odd Frobenius model evaluated with the logarithmically weighted prime average. Summing first over finitely many odd $d$ and using $\sum_{d\mid I}\varphi(d)=I$ bounds these sums by the weighted mean of $I_p$. Since the odd harmonic series diverges, it follows that
\[
\frac1{\log Q}\sum_{p\le Q}\frac{\log p}{g_p}\longrightarrow+\infty .
\]
[Odd coindex prime weights](HosoyaOddCoindexTestMass.lean) · [Divergence of the sieve denominator](HosoyaDivergentResidueSieve.lean)

For two distinct surviving integers, the product of the primes at which they coincide divides their difference. On an interval of length $X$ this gives a total log weight of at most $\log X$ per ordered pair. Cauchy–Schwarz applied to the occupied classes at each prime yields Gallagher's larger-sieve inequality. In particular, if $\log X\le H\log Q$ for fixed $H$, at most $o(Q)$ integers can survive, uniformly over the interval. Taking $Q=\lfloor X^{\min(\alpha,\delta)}\rfloor$ gives the stated bound. [Prime divisors of differences](HosoyaCoincidencePrimeWeights.lean) · [Residue collisions](HosoyaResidueCollisionCount.lean) · [Larger-sieve inequality](HosoyaLargerSieveInequality.lean) · [Gallagher, *A larger sieve*](https://matwbn.icm.edu.pl/ksiazki/aa/aa18/aa1819.pdf)

## Replay

In the pinned Formal Conjectures environment, the subpolynomial theorem uses 84 notebook modules. From the notebook checkout run

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaSubpowerPrimeCandidates)
~~~

An independent finite calculation iterated 2,574,833 Fibonacci-pair states at all 783 primes through 6,000. It checked the rank, period and residue bounds and tested 100 interval and cutoff pairs, including 82 nonempty instances of the larger-sieve inequality. The combined replay also checked the earlier polylogarithmic theorem against the shared definition of a passing candidate, using its pinned 15-module Wiener closure. [Earlier replay instructions](PolylogPrimeCandidateTests.md)

Lean 4.33.1 rebuilt and independently kernel-replayed 154 notebook modules in the combined audit, including the earlier polylogarithmic result. All 642 axiom reports, covering 41 named audit declarations, used at most `propext`, `Classical.choice` and `Quot.sound`. Two reports were axiom-free. All 285 recursively compiler-resolved Formal Conjectures sources matched the pin, including the umbrella imports.

The live canonical file matched the pinned source. The Left to Solve DeepMind export contained 26,907 entries and returned no match for the sequence identifiers. Searches of open and closed DeepMind and Open Math Agents issues and PRs found no matching candidate bound. The earlier personal result treats polylogarithmic testing ranges. [Original issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Canonical statement](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Polylogarithmic testing range](https://github.com/vincentkoc/solved-conjectures/pull/901)

Codex assisted with the formalization.
