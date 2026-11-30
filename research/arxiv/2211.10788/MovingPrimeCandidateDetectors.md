# Testing Lucas–Fibonacci prime candidates at square-root scale

Let $U_n=2F_n+F_{n+2}$, the upper sequence in the DeepMind question. To test whether an integer $y$ can equal any $U_n$, take primes $p\equiv3\bmod4$ in the band $Q<p\le2Q$. A prime in the band certifies exclusion if **both** $5y^2+44$ and $5y^2-44$ are quadratic nonresidues modulo $p$. In that case $y$ differs from every $U_n$ even modulo $p$. Write $K_Q$ for the number of primes in the band congruent to 3 modulo 4, and $D_Q(y)$ for the number giving this certificate. [Canonical sequence and question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Pell exclusion](LucasFibonacciPellPrimeMass.lean) · [Test definitions](HosoyaDetectorLocalMass.lean)

Set $Q=\lfloor\sqrt X\rfloor$. For every fixed $\varepsilon>0$, the fraction of primes $y\le X$ for which
$$
 |D_Q(y)-K_Q/4|\ge\varepsilon K_Q
$$
tends to zero. The number of exceptional integers in any translate $\{A,\ldots,A+X-1\}$ is also $o(\pi(X))$, uniformly in the choice of $A=A(X)$. These conclusions are unconditional. The earlier one-quarter theorem fixes one candidate outside the two diagonals and takes a logarithmic density over testing primes. Here the candidates and the testing band grow together, and exceptional candidates are counted. The infinitude of prime values on the upper diagonal remains open. [Density for prime candidates](HosoyaPrimeCandidateDetectors.lean.in) · [Earlier fixed-candidate theorem](https://github.com/vincentkoc/solved-conjectures/pull/326)

## Residues at one testing prime

Write $\chi_p$ for the Legendre symbol, extended by zero. At every prime $p>44$ congruent to 3 modulo 4, the exact number $c_p$ of residues detected modulo $p$ satisfies
$$
 4c_p=p-3+2\chi_p(5)+2\chi_p(10).
$$
More generally, replacing $5y^2\pm44$ by $ay^2\pm b$ gives the same formula with $5,10$ replaced by $a,2a$ for any nonzero $a,b$ in the field. The pair correlation is $-1$. Indeed an even function has the same complete sum at $x^2$ as at $x$ when $\chi_p(-1)=-1$. Applying this to the product of the two characters reduces the quartic sum to the complete quadratic sum. Subtracting the contributions where an argument is zero gives the displayed formula. [Character sums](HosoyaDetectorCharacterSums.lean) · [Exact count](HosoyaDetectorResidueCount.lean) · [Quadratic conic sum](../../green/Green33RuzsaQuadraticSum.lean)

## Number of exceptions

Let $\mu_Q=\sum_p c_p/p$ over the testing band. The local means give $|\mu_Q-K_Q/4|\le7K_Q/(4Q)$ for $Q\ge44$. The centered indicators at distinct primes are orthogonal on their full product of residue rings. The periodic large sieve bounds their squared sum on an interval of length $X$ by
$$
 2\bigl(X+2(2Q)^2H_{(2Q)^2}\bigr)K_Q/4,
$$
where $H_j$ is the harmonic number. Translating the interval preserves both the component periods and their complete second moment. The fixed-progression prime number theorem gives $K_Q\sim Q/(2\log Q)$. Thus, for all sufficiently large $Q$ depending on $\varepsilon$ and every $X\le4Q^2$, the exceptional count is at most $352 Q(\log Q)^2/\varepsilon^2$ in every translate. [Large sieve](../1104.1579/CunninghamPeriodicLargeSieve.lean) · [Translated sampling](HosoyaDetectorSampling.lean) · [Variance](HosoyaDetectorVariance.lean) · [Exceptional count](HosoyaDetectorConcentration.lean) · [Testing-prime supply](HosoyaDetectorPrimeSupply.lean.in) · [Power saving](HosoyaDetectorPowerSaving.lean.in)

An independent residue enumeration checked the exact local formula on 298,407 residues at 217 primes through 3,000, including the smaller eligible primes other than 11. At $X=160000$ the band contained 31 testing primes. Of the prime candidates through $X$, 1,416 had a testing fraction differing from one quarter by at least $1/8$. Across all integer candidates the corresponding count was 15,202.

## Replay

The ordinary density uses the fixed-progression prime number theorem from the checked Wiener build at commit 55270df807213fc3584523d09e0311d7dc073ff5. Set WIENER_ROOT to its compiled source and object root. [External theorem](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean) · [Build instructions](../theta-sum/NATURAL-PRIME-MEAN.md)

~~~sh
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/2211.10788"
for name in HosoyaDetectorPrimeSupply HosoyaDetectorPowerSaving HosoyaPrimeCandidateDetectors; do
  cp "$topic/$name.lean.in" "$topic/$name.lean"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaPrimeCandidateDetectors
' sh "$WIENER_ROOT" "$snapshot")
~~~

Lean 4.33.1 rebuilt and independently kernel-replayed 54 notebook modules. All 331 axiom reports, including 34 named declarations in the separate audit, used at most `propext`, `Classical.choice` and `Quot.sound`. One report was axiom-free. All 283 compiler-resolved Formal Conjectures sources matched the pin. The 15-module external Wiener and Architect closure matched 66 frozen source and object identities.

The pinned Lucas–Fibonacci declaration matched the live DeepMind source. DeepMind's issue and statement PR concern infinitude of prime sequence values. The targeted Open Math Agents searches returned no matches, and none of the 26,415 Left to Solve records matched the canonical problem. The notebook's fixed-candidate prime-density criterion and its sieve for translates of multiple indices have different quantifiers from the moving prime band here. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Fixed-candidate criterion](https://github.com/vincentkoc/solved-conjectures/pull/326) · [Multiple-index sieve](https://github.com/vincentkoc/solved-conjectures/pull/750)

Codex assisted with the formalization.
