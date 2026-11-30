# False prime candidates for almost all power-sized moduli

Let \(U_n=F_n+L_{n+1}\), and prescribe its integer companion \(b(a)\) by the rounded golden ratio with the initial corrections. A prime \(a\le X\) passes a bank \(B\) if for every \(q\in B\) the pair \((a,b(a))\) equals some consecutive pair \((U_n,U_{n+1})\) modulo \(q\). The two coordinates use one index at each modulus. Different moduli may have different witnesses. Count a passing prime only if it lies outside the entire upper sequence. Write \(F_X(B)\) for this count divided by \(\pi(X)\). [Prime-value problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching, Flórez, Luca, Mukherjee and Saunders](https://arxiv.org/abs/2211.10788)

Suppose every modulus in \(B\) divides \(M>0\). Let \(A(B,M)\) count the accepted pairs modulo \(M\) with first coordinate coprime to \(M\), and put \(R=A(B,M)/(M\varphi(M))\). For each nonnegative integer \(d\), all sufficiently large \(X\) satisfy the following statement simultaneously for every positive \(Q\) with \(Q^{111}\le X\). At most \(Q/(\log X)^d\) moduli \(1\le M\le Q\) fail to give the bounds
\[
 R/32768\ \le\ F_X(B)\ \le\ 390R
\]
for every bank of divisors of \(M\). A single exceptional set works for all banks. For any growing \(Q(X)\) in this range, the proportion of prime moduli \(p\le Q(X)\) that fail tends to zero. It is eventually at most \(2/\log X\). [All moduli](HosoyaPowerBankCounts.lean.in) · [Prime moduli](HosoyaPowerPrimeModuli.lean.in)

The earlier result gives a bound for every individual polylogarithmic modulus. The power-range conclusion allows an exceptional set, so it gives no pointwise assertion for a prescribed growing primorial. The infinitude of actual prime values \(U_n\) remains open. [Individual polylogarithmic moduli](GrowingPrimorialPrimeCounts.md)

## Estimates

Take \(W=\max(Q,1+\lfloor\log_2 X\rfloor)\) and \(L=10^6W^2\). The explicit golden-rotation Vaughan estimate controls every required nonconstant frequency \(k\le32M\) with normalized error \(11/L\). Its cost is at most \(26624(32W)^{10}L^{50}\), eventually at most \(W^{111}\le X\). Fourier projection gives the same bound inside each input class. The error after multiplying by \(M\varphi(M)\) is at most \(1/8192\). [Frequency budget](HosoyaPowerArcBudget.lean.in) · [Reduced arcs](HosoyaPowerReducedArcs.lean.in) · [Banks and Shparlinski on primes in Beatty sequences](https://arxiv.org/abs/0708.1015)

For the constant Fourier term, put \(M\) in the exceptional set if its maximal weighted discrepancy exceeds \(X/(4Q)\). Weighted Bombieri–Vinogradov bounds their total discrepancy, hence their number. Every remaining reduced class has normalized Mangoldt mass between \(1/(4\varphi(M))\) and \(3/\varphi(M)\). The disjoint cell sums pass to ordinary primes after removing higher prime powers, the initial corrections and actual sequence values. The square-root error remains affordable for \(M^{16}\le X\). [Exceptional set](HosoyaPowerModulusExceptions.lean.in) · [Class mass](HosoyaPowerClassMass.lean.in) · [Removal of weights](HosoyaPowerPrimeErrors.lean.in)

At \(X=100000\) direct enumeration tested all 9,592 primes, all \(M\le60\), and 405 banks after removing divisibility redundancies. The observed \(F_X(B)/R\) ranged from about 0.8693 at \(M=31,B=\{31\}\) to 1.0742 at \(M=48,B=\{16,24\}\). This finite comparison checks the two counting conventions independently of the eventual cutoff.

Lean 4.33.1 independently rebuilt and kernel-replayed 88 notebook modules against 283 Formal Conjectures sources at the pinned revision. The replay recorded 400 axiom reports covering all 47 named declarations. Two reports were axiom-free. The others used only `propext`, `Classical.choice` and `Quot.sound`. It verified the 916 source hashes and prior kernel receipts of the weighted Bombieri–Vinogradov closure. Two additional modules, including `PrimeNumberTheoremAnd.Wiener`, were checked against the same PrimeNumberTheoremAnd revision used by that closure. [Verified distribution input](https://github.com/vincentkoc/solved-conjectures/pull/502) · [External dependency manifest](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/lake-manifest.json) · [Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/0f15a38c619298b5cd786d39a84dd4bb8997324c/PrimeNumberTheoremAnd/Wiener.lean)

Set `ANALYTIC_ROOT` to the colon-separated directories containing the verified external sources and objects for the pinned Lean and mathlib versions. Set `FC` to the pinned Formal Conjectures checkout. From the notebook root, activate the external-dependent modules in a temporary snapshot and replay the endpoint. [External build](../1104.1579/PrescribedTerminalPrimes.md) · [Notebook replay](../../README.md#replay)

~~~sh
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/2211.10788"
for name in \
  HosoyaArcMomentMass HosoyaArcSamplePacking HosoyaCenteredPrimeArcs \
  HosoyaGoldenProgressionLaw HosoyaMovingBankExceptions HosoyaMovingProgressionMass \
  HosoyaPolylogArcWeights HosoyaPolylogBankCounts HosoyaPolylogClassMass \
  HosoyaPolylogTableMass HosoyaPowerArcBudget HosoyaPowerBankCounts \
  HosoyaPowerClassMass HosoyaPowerModulusExceptions HosoyaPowerPrimeErrors \
  HosoyaPowerPrimeModuli HosoyaPowerReducedArcs HosoyaPrimeBankDensity \
  HosoyaPrimeErrorBudget HosoyaPrimeFourierProjection HosoyaPrimeResidueTables \
  HosoyaPrimeRotationAtoms HosoyaPrimeRotationBalls HosoyaPrimeRoundedDistribution \
  HosoyaPrimeSparseValues HosoyaProgressionPhaseMoments HosoyaReducedArcMass \
  HosoyaRoundedResidueArc HosoyaShortArcGeometry HosoyaUniformArcEstimates \
  HosoyaUniformGoldenMoments HosoyaVaughanGoldenBudget HosoyaVaughanPhaseConvolutions \
  HosoyaVaughanRemainders HosoyaVaughanShortKernels; do
  cp "$topic/$name.lean.in" "$topic/$name.lean"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaPowerPrimeModuli
' sh "$ANALYTIC_ROOT" "$snapshot")
~~~

Codex assisted with the formalization.
