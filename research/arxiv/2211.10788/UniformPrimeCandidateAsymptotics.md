# Uniform relative counts of false prime Lucas–Fibonacci candidates

Let \(U_n=F_n+L_{n+1}\). For a candidate \(p\) use the prescribed companion \(b(p)\), obtained by rounding the golden-ratio multiple with the initial corrections. A bank \(B\) accepts \(p\) when for each \(q\in B\), some consecutive pair \((U_n,U_{n+1})\) equals \((p,b(p))\) modulo \(q\). The index can vary with \(q\). Let \(F_X(B)\) be the number of accepted primes through \(X\) outside the entire sequence, divided by \(\pi(X)\). [Pinned sequence and open conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching, Flórez, Luca, Mukherjee and Saunders](https://arxiv.org/abs/2211.10788)

For \(M>0\) and a bank of divisors of \(M\), count the accepted residue pairs modulo \(M\) whose first coordinate is coprime to \(M\). Divide this count by \(M\varphi(M)\) to obtain \(R(B,M)>0\). For every nonnegative integer \(a\) and every \(\varepsilon>0\), all sufficiently large \(X\) satisfy
\[
  \left|\frac{F_X(B)}{R(B,M)}-1\right|<\varepsilon
\]
simultaneously for **every** \(1\le M\le(1+\lfloor\log_2 X\rfloor)^a\) and every bank \(B\) of divisors of \(M\). The relative estimate covers sparse tables whose local rate tends to zero. [Uniform theorem](HosoyaUniformPrimeBankAsymptotic.lean.in)

For \(Y(X)\to\infty\) with \(Y(X)\le K\log\log X\) eventually, take the single modulus \(M=\prod_{p\le Y(X)}p\). Its test requires one common witnessing index across all primes in the product. The ordinary prime proportion divided by its exact local rate tends to one along this growing family. The earlier logarithmic exponent was \(-2\). The canonical infinitude question for actual prime values remains open. [Moving primorial theorem](HosoyaMovingPrimeRelativeAsymptotic.lean.in) · [Earlier exponent](GrowingPrimorialPrimeCounts.md)

## Arc approximation and prime counts

Put \(H=1+\lfloor\log_2X\rfloor\). On a grid of \(N=2(MH)^3\) points, the squared geometric sums divided by \(N^2\) add to one. Enlarge and contract the rounded cell by \((MH)^2\) grid steps. The discarded tails have pointwise mass at most \(N/(4(MH)^4)\), including at the endpoints of the open cell. If all Gram entries have error at most \(\eta\), the relative-width estimate for weights of total mass \(m\) is \(|M\,\mathrm{arc}-m|\le3m/H+MN\eta\). The required frequencies grow polynomially in \(H\). The existing golden-rotation estimates therefore supply sufficient decay uniformly in the center and modulus. Weighted Bombieri–Vinogradov and the prime number theorem supply the constant term. [Grid partition](HosoyaFejerGridPartition.lean.in) · [Open-cell bounds](HosoyaFejerGridSandwich.lean.in) · [Relative estimate](HosoyaFejerRelativeArcBound.lean.in) · [Reduced classes](HosoyaUniformReducedClassMean.lean.in) · [Banks and Shparlinski on Beatty primes](https://arxiv.org/abs/0708.1015)

Summing disjoint cells costs an error proportional to their count. To pass from Mangoldt weights to ordinary primes, discard primes up to \(X^{1-u}\) for fixed small \(u>0\). Above this threshold \(\log p\ge(1-u)\log X\). The small-prime cost, higher prime powers, rounding exceptions and true sequence values are negligible even after multiplication by \(M\varphi(M)\). The normalization \(\pi(X)\log X/X\to1\) then gives relative error at most \(14u\) for sufficiently large \(X\). [Disjoint tables](HosoyaPolylogTableAsymptotic.lean.in) · [Prime cutoff](HosoyaPrimeWeightCutoff.lean) · [Normalization](HosoyaOrdinaryPrimeNormalization.lean)

Independent finite calculations evaluated the closed sine formula at 652 rational inputs on 20 grids, including the exact arc endpoints and nearby points on both sides. All 1,484,600 grid weights satisfied the partition and sandwich checks in aggregate. The largest numerical partition error was below \(2.46\times10^{-11}\).

Direct iteration of the companion recurrence modulo \(210\) gave local rate \(1/126\). Among the 78,498 primes through \(10^6\), exactly 634 passed this synchronized test outside the sequence, giving \(F_X/R\approx1.018\). At modulus \(2310\) the local rate was \(1/13860\), with nine passing false primes at the same cutoff. These are finite checks of the counting convention.

Lean 4.33.1 independently rebuilt and kernel-replayed 116 notebook modules against 285 Formal Conjectures sources at the pinned revision. The replay recorded 448 axiom reports covering all 37 named declarations. One report was axiom-free. The others used only `propext`, `Classical.choice` and `Quot.sound`. It verified the 916 source hashes and prior kernel receipts of the weighted Bombieri–Vinogradov closure. Two additional modules, including `PrimeNumberTheoremAnd.Wiener`, were checked against the same PrimeNumberTheoremAnd revision used by that closure. [Verified distribution input](https://github.com/vincentkoc/solved-conjectures/pull/502) · [External dependency manifest](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/lake-manifest.json) · [Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/0f15a38c619298b5cd786d39a84dd4bb8997324c/PrimeNumberTheoremAnd/Wiener.lean)

Set `ANALYTIC_ROOT` to the colon-separated directories containing the verified external sources and objects for the pinned Lean and mathlib versions. Set `FC` to the pinned Formal Conjectures checkout. From the notebook root, activate the external-dependent modules in a temporary snapshot and replay the endpoint. [External build](../1104.1579/PrescribedTerminalPrimes.md) · [Notebook replay](../../README.md#replay)

~~~sh
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/2211.10788"
for name in \
  HosoyaArcMomentMass HosoyaArcSamplePacking HosoyaCenteredPrimeArcs \
  HosoyaFejerGridPartition HosoyaFejerGridSamples HosoyaFejerGridSandwich \
  HosoyaFejerRelativeArcBound HosoyaGoldenProgressionLaw HosoyaMovingBankExceptions \
  HosoyaMovingPrimeRelativeAsymptotic HosoyaMovingPrimorialExponent HosoyaMovingProgressionMass \
  HosoyaPolylogArcAsymptotic HosoyaPolylogArcWeights HosoyaPolylogBankCounts \
  HosoyaPolylogClassMass HosoyaPolylogTableAsymptotic HosoyaPolylogTableMass \
  HosoyaPrimeBankDensity HosoyaPrimeBankProduct HosoyaPrimeErrorBudget \
  HosoyaPrimeFourierProjection HosoyaPrimeResidueTables HosoyaPrimeRotationAtoms \
  HosoyaPrimeRotationBalls HosoyaPrimeRoundedDistribution HosoyaPrimeSparseValues \
  HosoyaPrimorialPrimeMass HosoyaProgressionPhaseMoments HosoyaReducedArcMass \
  HosoyaRoundedCellPacking HosoyaRoundedCellSpacing HosoyaRoundedResidueArc \
  HosoyaShortArcGeometry HosoyaSmallPrimeCutoffErrors HosoyaSynchronizedExponent \
  HosoyaSynchronizedFiniteCounts HosoyaSynchronizedTables HosoyaUniformArcEstimates \
  HosoyaUniformGoldenMoments HosoyaUniformPrimeBankAsymptotic HosoyaUniformReducedClassMean \
  HosoyaVaughanGoldenBudget HosoyaVaughanPhaseConvolutions HosoyaVaughanRemainders \
  HosoyaVaughanShortKernels; do
  cp "$topic/$name.lean.in" "$topic/$name.lean"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaMovingPrimeRelativeAsymptotic
' sh "$ANALYTIC_ROOT" "$snapshot")
~~~

Codex assisted with the formalization.
