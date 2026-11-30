# Polylogarithmic prime tests for Lucas–Fibonacci candidates

Put $U_n=2F_n+F_{n+2}$ and fix $B>1$. In **every** interval $A\le y<A+X$ of nonnegative integers, at most $X^{1-\delta}$ candidates can occur as $U_n$ modulo every prime at most $4\lfloor(2\log X)^B\rfloor$, for any $0<\delta<(B-1)/(2B)$ and all sufficiently large $X$. The witnessing index $n$ may depend on the modulus. The sample threshold depends on $B,\delta$ and is uniform in $A$. This is an unconditional bound on a finite congruence test. The infinitude of actual prime values of $U_n$ remains open. [Prime-test theorem](HosoyaPolylogPrimeTests.lean.in) · [Pinned sequence and prime-values declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al., Question 1](https://arxiv.org/pdf/2211.10788)

The same bound holds for the number of candidates lacking a particular obstruction. Take $k=\lfloor(2\log X)^B\rfloor$ and test only primes $p\equiv3\bmod4$ in $2k<p\le4k$. If both $5y^2+44$ and $5y^2-44$ are nonsquares modulo one such prime, every $U_n$ misses $y$ modulo $p$. With $B=2$, the bound gives $X^{3/4+\varepsilon}$ for any $0<\varepsilon<1/4$ using primes of size $O((\log X)^2)$. More generally the exponent can approach $1/2$ as the fixed logarithmic power increases. The earlier moving-detector theorem controls the fraction of positive tests using primes near $\sqrt X$. [Pell obstruction](PellDetectingPrimeMass.md) · [Square-root testing band](MovingPrimeCandidateDetectors.md)

## Proof

For each test prime, at least $\lfloor k/3\rfloor$ residue classes supply the obstruction. Translating these classes by $-A$ lets the same large sieve count survivors in any interval. If $K$ primes occur in the band, products of $r$ distinct testing primes supply a sieve denominator of at least $\binom Kr(\lfloor k/3\rfloor/(4k))^r$. The ordinary prime number theorem in the progression $3\bmod4$ gives $k\le2K\log(2k)$ eventually. [Finite residue estimate](HosoyaDetectorProducts.lean) · [Product-sieve weight](HosoyaDetectorProductMass.lean) · [Supply of testing primes](HosoyaDetectorPrimeSupply.lean.in)

Set $Z=16k^2$ and $r=\lfloor(2\log X)/(2\log Z)\rfloor$. The products have size at most $(4k)^r\le\sqrt X$. Normalizing the lower bound by $W=k\log2/(32r\log Z)$ gives at least $W^r$ in the denominator. For each $e<(B-1)/(2B)$ with $e>0$, this exceeds or equals $X^e$ eventually. Choosing $e>\delta$ absorbs the factor $6(1+\log X)$ in the large-sieve cost. [Depth and level](HosoyaPolylogDetectorDepth.lean) · [Bound for surviving candidates](HosoyaPolylogPrimeTests.lean.in) · [Fixed-order sieve](../1104.1579/CunninghamFixedOrderAmplifier.lean)

At $B=2$ an independent residue sieve tested six translated intervals. At $X=200{,}000$ the band had 79 testing primes and left 49 candidates on $[0,X)$, including 17 primes. It left none on $[1{,}000{,}000,1{,}000{,}000+X)$. These are counts for the simultaneous Pell test.

## Replay

Set WIENER_ROOT to the compiled fixed-progression prime number theorem closure for the pinned environment. [External theorem](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [Build instructions](../theta-sum/NATURAL-PRIME-MEAN.md)

~~~sh
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/2211.10788"
for name in HosoyaDetectorPrimeSupply HosoyaPolylogPrimeTests; do
  cp "$topic/$name.lean.in" "$topic/$name.lean"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaPolylogPrimeTests
' sh "$WIENER_ROOT" "$snapshot")
~~~

Lean 4.33.1 rebuilt and independently kernel-replayed 72 notebook modules, including the audit of 21 named declarations. All 387 axiom reports used at most `propext`, `Classical.choice` and `Quot.sound`. One report was axiom-free. All 285 recursively compiler-resolved Formal Conjectures sources, including the top-level imports, matched the pin.

The canonical Lucas–Fibonacci declaration matched the live DeepMind source. Its issue and statement PR ask for infinitely many prime values of the sequence. Targeted searches found no matching Open Math Agents work or entry among 26,652 Left to Solve records. The earlier square-root-band result estimates the proportion of detecting primes. Here the bound counts candidates surviving all tests at a polylogarithmic cutoff. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Square-root testing band](https://github.com/vincentkoc/solved-conjectures/pull/893)

Codex assisted with the formalization.
