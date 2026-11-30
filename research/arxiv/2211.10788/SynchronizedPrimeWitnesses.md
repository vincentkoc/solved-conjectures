# One index for every Lucas–Fibonacci congruence

Let \(U_n=F_n+L_{n+1}\), let \(C(a)\) be the rounded successor from the notebook, and let \(M_y=\prod_{q\le y,\ q\ \mathrm{prime}}q\). Test a prime candidate \(a\) by asking for an index \(n\) satisfying both \(U_n\equiv a\) and \(U_{n+1}\equiv C(a)\) modulo \(M_y\). For fixed \(y\), let \(S_y\) be the limiting proportion among primes \(a\le X\) which pass yet never occur as \(U_n\). This positive density exists, and
\[
\lim_{y\to\infty}\frac{\log S_y}{y}=-2.
\]
The limit first takes \(X\to\infty\) at fixed \(y\). [Prime-candidate density](HosoyaSynchronizedTables.lean.in) · [Exponential rate](HosoyaSynchronizedExponent.lean.in)

Allowing a different witnessing index for each prime \(q\le y\) gives a second positive density \(I_y\). For every \(\varepsilon>0\), all sufficiently large \(y\) satisfy
\[
-\tfrac32-\varepsilon\le \frac{\log I_y}{y}\le-1+\varepsilon,
\qquad
\frac{\log(I_y/S_y)}y\ge\tfrac12-\varepsilon.
\]
The congruences at any one prime are identical in the two tests. Coordination of the witnesses accounts for the exponential difference. [Comparison theorem](HosoyaPrimorialWitnessGap.lean.in) · [Fixed independent product](HosoyaPrimeBankProduct.lean.in)

## Counting the pairs

Write \(A_M\) for the number of residue pairs \((U_n,U_{n+1})\bmod M\) with first coordinate coprime to \(M\). Equidistribution of the rounded successor among primes gives \(S_y=A_{M_y}/(M_y\varphi(M_y))\). The index \(0\) supplies an admissible pair. An actual common period \(R\) for the sequence modulo each prime through \(y\) bounds \(A_{M_y}\) from above. The notebook's shifted-prime sieve supplies such a period with \(\log R\ll y(1+\log\log y)/\log y\). Extending its periodicity conclusion to every index makes the same bound hold for both coordinates in a single witness. Each denominator factor has logarithm asymptotic to \(y\). [Common period](HosoyaCompressedReturn.lean) · [Earlier period construction](RoughPrimeFactorWindows.md) · [Primorial and totient](HosoyaPrimorialPrimeMass.lean.in)

For the independent tests the numerator is \(\prod_{q\le y}A_q\). If \(A_q<k\), then \(q\mid\prod_{i=1}^{2k}(U_i-1)\): consecutive terms are coprime, so one index from each of the \(k\) adjacent pairs gives a nonzero first coordinate. A collision between two chosen states can be shifted backwards to a return to the initial pair. The product of return differences is positive and has logarithm \(O(k^2)\). Taking \(k\) of order \(\sqrt y/d\) and then letting \(d\) grow forces \(\sum_{q\le y}\log A_q\ge(\frac12-o(1))y\). The two possible signs of the quadratic norm give the upper bound \(A_q\le4\varphi(q)\). [Return differences](HosoyaSmallOrbitProduct.lean.in) · [Exceptional prime mass](HosoyaSmallOrbitMass.lean.in) · [Square-root cutoff](HosoyaIndependentMassFloor.lean.in) · [Local norm estimate](HosoyaPrimeBankNormBound.lean.in)

At \(y=43\), direct enumeration gives a common period of \(1{,}053{,}360\), with \(252{,}756\) admissible pairs. Independent witnesses give \(1{,}065{,}328{,}453{,}169{,}971{,}200\) admissible pairs in the same residue space.

DeepMind asks whether infinitely many distinct \(U_n\) are prime. These densities count primes outside the sequence and leave the canonical infinitude question open. [Canonical conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching, Flórez, Luca, Mukherjee and Saunders](https://arxiv.org/abs/2211.10788)

Lean 4.33.1 independently rebuilt and kernel-replayed 102 notebook modules. The audit recorded 468 axiom reports, including 51 named declarations and one axiom-free report. The only dependencies reported were `propext`, `Classical.choice` and `Quot.sound`. All 285 recursively resolved Formal Conjectures sources matched the pinned revision. The proof used the 44 frozen Vaughan, Wiener and Architect modules from the fixed-bank result. [Prior replay and analytic source pins](https://github.com/vincentkoc/solved-conjectures/pull/958) · [Source of the fixed-progression PNT](../theta-sum/NATURAL-PRIME-MEAN.md)

The live DeepMind declaration matched the pinned source. DeepMind issue and pull-request searches found the statement issue and its formalization. Open Math Agents and the 27,869-record Left to Solve snapshot returned no matching result. The order-growth argument is specific to this pair test. [Statement issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement pull request](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

Set `ANALYTIC_ROOT` to the directory containing the source files and corresponding compiled objects for the 44 external modules above, built with the pinned Lean and mathlib. The Vaughan roots are `BombieriVinogradov.Proof.VaughanIdentity.Main`, `BombieriVinogradov.Assembly.VaughanMeanValue.TypeITwo` and `BombieriVinogradov.Assembly.VaughanMeanValue.TypeIIBlock`. The fixed-progression root is `PrimeNumberTheoremAnd.Wiener`. Enable the transitive templates in a temporary notebook snapshot.

~~~sh
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/2211.10788"
for name in \
  HosoyaDetectorPrimeSupply HosoyaFiniteCompanionTest HosoyaGoldenProgressionLaw \
  HosoyaIndependentMassFloor HosoyaPrimeBankDensity HosoyaPrimeBankLocalTables \
  HosoyaPrimeBankNormBound HosoyaPrimeBankProduct HosoyaPrimeFourierProjection \
  HosoyaPrimeResidueTables HosoyaPrimeRotationAtoms HosoyaPrimeRotationBalls \
  HosoyaPrimeRoundedDistribution HosoyaPrimeSparseValues HosoyaPrimorialPrimeMass \
  HosoyaPrimorialWitnessGap HosoyaProgressionPhaseMoments HosoyaRobustCompanionPrimes \
  HosoyaRoundedResidueArc HosoyaSmallOrbitMass HosoyaSmallOrbitProduct \
  HosoyaSynchronizedExponent HosoyaSynchronizedTables HosoyaVaughanGoldenBudget \
  HosoyaVaughanPhaseConvolutions HosoyaVaughanRemainders HosoyaVaughanShortKernels; do
  cp "$topic/$name.lean.in" "$topic/$name.lean"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaPrimorialWitnessGap
' sh "$ANALYTIC_ROOT" "$snapshot")
~~~

Codex assisted with the formalization.
