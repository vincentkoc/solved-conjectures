# The half-logarithmic cutoff for finite Lucas–Fibonacci tests

Write $U_n=F_n+L_{n+1}$, let $C(a)$ be the rounded successor, and put $M_y=\prod_{p\le y}p$. A candidate $a$ passes if one index $n$ satisfies $(U_n,U_{n+1})\equiv(a,C(a))\pmod{M_y}$. Take any integer cutoff $y=y(X)$ with $y/\log(1+X)\to t>0$. Let $F(X)$ count nonvalues $a\le X$ coprime to $M_y$ that pass, and let $P(X)$ count all prime nonvalues $a\le X$ that pass. Then
\[
\frac{\log(1+F(X))}{\log(1+X)}\longrightarrow\max(0,1-2t),\qquad
\limsup_{X\to\infty}\frac{\log(1+P(X))}{\log(1+X)}\le\max(0,1-2t).
\]
Thus at and above the half-logarithmic cutoff the number of surviving false prime candidates is at most $X^\varepsilon$ for each fixed $\varepsilon>0$ and all sufficiently large $X$. Below the cutoff the exact exponent is proved for coprime integers. The prime count has an upper bound. [Joint theorem](HosoyaHalfLogPrimeWindow.lean.in) · [General sample and cutoff functions](HosoyaJointPrimorialLimits.lean.in)

The earlier primorial density fixes $y$ while the sample grows. The finite estimates here hold for the growing cutoff itself. For the upper bound, two positive candidates $a<b$ in the same rounded residue pair satisfy $M^2\le3(b-a)$. Indeed $M$ divides both differences, and the norm of the resulting nonzero integral element of $\mathbb Z[(1+\sqrt5)/2]$ has absolute value at least one. The rounded-coordinate difference has error less than one before division by $M$. This gives at most $1+\lfloor3X/M^2\rfloor$ candidates per pair. The number of admissible unit pairs modulo $M_y$ is $\exp(o(y))$ by the earlier common-period bound. [Spacing](HosoyaRoundedCellSpacing.lean.in) · [Packing](HosoyaRoundedCellPacking.lean.in) · [Finite counts](HosoyaSynchronizedFiniteCounts.lean.in)

For the lower bound, choose a Fibonacci denominator $q$ between $4M$ and $8M$. Its next Fibonacci number is coprime to $q$ and gives a rational approximation to the golden ratio of error at most $1/q^2$. In any block of $q$ consecutive rotation positions the permuted rational grid reaches a point close enough to give the prescribed rounded residue. Using the initial pair $(1,4)$ gives a coprime passing candidate in every block of size $8M^2$ beyond the first. At most $O(\log(1+X))$ candidates are actual sequence values. With $\log M_y/y\to1$, the two finite estimates yield the exponent. [Fibonacci grids](HosoyaGoldenCoverGrids.lean) · [Rotation cover](HosoyaGoldenBlockCover.lean.in) · [Integer witnesses](HosoyaSynchronizedWitnessBlocks.lean.in)

At $X=400000$, enumeration of the admissible pairs for $M=11,30,210,2310$ gave respectively $5,48,80,80$ pairs. Among $10\le a\le X$, the counts per pair ranged respectively from $3305$ to $3306$, from $443$ to $446$, from $8$ to $10$, and from $0$ to $1$. These finite checks include actual values.

The canonical question asks whether infinitely many distinct $U_n$ are prime. The finite counts concern candidates outside the sequence. [Pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching, Flórez, Luca, Mukherjee and Saunders](https://arxiv.org/abs/2211.10788)

Lean 4.33.1 independently rebuilt and kernel-replayed 89 notebook modules. The 398 axiom reports cover all 25 named declarations. One report was axiom-free. The other reports use only `propext`, `Classical.choice` and `Quot.sound`. The 285 compiler-resolved Formal Conjectures sources matched the pinned Git blobs. The proof reused the same 44 kernel-replayed Vaughan, Wiener and Architect modules, with their frozen objects checked before replay. [Analytic closure and sources](https://github.com/vincentkoc/solved-conjectures/pull/958) · [Fixed-cutoff density](https://github.com/vincentkoc/solved-conjectures/pull/963)

The live DeepMind source matched the pin. The matching issue and pull request formalize the prime-values conjecture. Left to Solve and Open Math Agents returned no matching finite-sample exponent. The earlier logarithmic recognition theorem counts accepting primes in a specified residue class and gives individual false candidates by construction. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [DeepMind formalization](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Logarithmic recognition](https://github.com/vincentkoc/solved-conjectures/pull/951)

Set `ANALYTIC_ROOT` to the directory containing the source files and corresponding compiled objects for the 44 external modules above, built with the pinned Lean and mathlib. The Vaughan roots are `BombieriVinogradov.Proof.VaughanIdentity.Main`, `BombieriVinogradov.Assembly.VaughanMeanValue.TypeITwo` and `BombieriVinogradov.Assembly.VaughanMeanValue.TypeIIBlock`. The fixed-progression root is `PrimeNumberTheoremAnd.Wiener`. Enable the transitive templates in a temporary notebook snapshot.

~~~sh
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/2211.10788"
for name in \
  HosoyaGoldenBlockCover HosoyaGoldenProgressionLaw HosoyaGrowingSampleBounds \
  HosoyaGrowingSampleLogs HosoyaHalfLogPrimeWindow HosoyaJointPrimorialLimits \
  HosoyaPrimeBankDensity HosoyaPrimeBankProduct HosoyaPrimeFourierProjection \
  HosoyaPrimeResidueTables HosoyaPrimeRotationAtoms HosoyaPrimeRotationBalls \
  HosoyaPrimeRoundedDistribution HosoyaPrimeSparseValues HosoyaPrimorialPrimeMass \
  HosoyaProgressionPhaseMoments HosoyaRoundedCellPacking HosoyaRoundedCellSpacing \
  HosoyaRoundedResidueArc HosoyaSynchronizedFiniteCounts HosoyaSynchronizedTables \
  HosoyaSynchronizedWitnessBlocks HosoyaVaughanGoldenBudget HosoyaVaughanPhaseConvolutions \
  HosoyaVaughanRemainders HosoyaVaughanShortKernels; do
  cp "$topic/$name.lean.in" "$topic/$name.lean"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaHalfLogPrimeWindow
' sh "$ANALYTIC_ROOT" "$snapshot")
~~~

Codex assisted with the formalization.
