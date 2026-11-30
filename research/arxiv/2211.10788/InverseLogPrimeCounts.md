# Inverse-logarithmic errors for prime Lucas–Fibonacci candidate counts

Let \(U_n=F_n+L_{n+1}\). For each prime \(p\), use its prescribed companion \(b(p)\), given by rounding the golden-ratio multiple with the initial corrections. A finite bank \(B\) accepts \(p\) when for every \(q\in B\), some \((U_n,U_{n+1})\) equals \((p,b(p))\) modulo \(q\). The witnessing index may depend on \(q\). A false candidate is an accepted prime outside the sequence. [Sequence and canonical prime-values conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching, Flórez, Luca, Mukherjee and Saunders](https://arxiv.org/abs/2211.10788)

Write \(F_X(B)\) for the proportion of primes through \(X\) that are false candidates. If \(B\) consists of divisors of \(M\), let \(R(B,M)\) be the number of accepted reduced residue pairs modulo \(M\), divided by \(M\varphi(M)\). The pair \((1,4)\) ensures \(R(B,M)>0\). For every pair of nonnegative integers \(a,d\), all sufficiently large \(X\) and every positive \(Q\) with \(Q^{562}\le X\) satisfy
\[
 \#\{1\le M\le Q:\text{some bank of divisors of }M
       \text{ has } |F_X(B)/R(B,M)-1|>(\log X)^{-a}\}
       \le Q(\log X)^{-d}.
\]
One exceptional set covers every bank. If \(Q=Q(X)\to\infty\) satisfies the same power bound, the proportion of exceptional prime moduli among the primes through \(Q\) is also at most \((\log X)^{-d}\) eventually. Every modulus \(M\le(1+\lfloor\log_2 X\rfloor)^u\) satisfies the relative estimate for every fixed \(u\), with no exceptional moduli in that range. [Power-range estimate](HosoyaPowerPrimePrecision.lean.in) · [Prime moduli and all polylogarithmic moduli](HosoyaInverseLogPrimeCounts.lean.in)

Earlier power-range results bounded the relative count between two constants for almost all moduli through \(X^{1/111}\). The earlier uniform asymptotic at polylogarithmic moduli had no stated convergence rate. The present estimate gives arbitrary inverse powers of the logarithm over a smaller fixed power range. All these estimates concern modular tests. Infinitude of prime values of \(U_n\) remains open. [Earlier power range](PowerModulusPrimeCounts.md) · [Earlier uniform asymptotic](UniformPrimeCandidateAsymptotics.md)

## Using every prefix of the prime sum

At endpoint \(X\) use the maximal weighted Bombieri–Vinogradov discrepancy of each modulus. It already bounds \(|\psi(y;q,r)-\psi(y)/\varphi(q)|\) simultaneously for every reduced class and every \(y\le X\). Center each prefix at its own global Mangoldt mass \(\psi(y)\). This keeps the common error from the global prime number theorem out of the quantitative estimate. [Exceptional moduli](HosoyaPrecisionExceptions.lean.in) · [Class centering](HosoyaPrefixClassCenter.lean.in) · [Weighted discrepancy definition](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/BombieriVinogradov/Definitions/WeightedDiscrepancy.lean)

For \(H=1+\lfloor\log_2 X\rfloor\), use \(A=H^{b+1}\) and a grid of \(2(MA)^3\) frequencies. The golden-rotation estimate pays for those frequencies with moment denominator \(22Q^5A^4\) for every \(\sqrt X\le y\le X\). The Fejér estimate then gives an absolute error of at most \(11X/(\log X)^b\) per cell after multiplication by \(M\varphi(M)\). Errors add over disjoint reduced cells, preserving their count as a factor. The proof uses the global PNT only for constant-factor comparisons. [Uniform frequency budget](HosoyaPrefixPhaseBudget.lean.in) · [Prefix arc error](HosoyaRawPrefixArc.lean.in) · [Tables](HosoyaLargePrefixTables.lean.in) · [Banks and Shparlinski on primes in Beatty sequences](https://arxiv.org/abs/0708.1015)

Removing higher prime powers costs \(O(\sqrt X)\) in each selected Mangoldt sum. For an initial prefix \(y<\sqrt X\), its entire prime logarithmic weight is at most \((\sqrt X+1)\log X\). A finite Abel transformation with weight \(1/\log(\max(2,n))\) turns uniform signed errors on the prime logarithmic sums into ordinary count errors, with factor \(1/\log2\). Correcting the companion at the initial terms, discarded primes dividing \(M\) and the true sequence values costs at most \(M+11+2\log X/\log2\) in the ordinary count. [Discrete Abel bound](HosoyaAbelPrefixWeights.lean) · [Removal of prime powers](HosoyaPrimePrefixRemoval.lean.in) · [Ordinary count transfer](HosoyaOrdinaryPrefixTables.lean.in)

An independent enumeration checked the finite Abel identity at all 1,229 prime prefixes through 10,000 for 505 choices of a common modulus and divisor bank with \(1\le M\le30\). It omitted the vacuous divisor \(1\) from each bank. Over 620,645 comparisons the maximum discrepancy between direct and reconstructed counts, normalized by \(M\varphi(M)\), was below \(1.78\times10^{-14}\). These checks concern the weighted-to-ordinary identity for reduced tables. The asymptotic threshold is unspecified.

Lean 4.33.1 independently rebuilt and kernel-replayed 98 notebook modules against 283 Formal Conjectures sources at the pinned revision. The replay recorded 418 axiom reports covering all 45 named declarations. One report was axiom-free. The others used only `propext`, `Classical.choice` and `Quot.sound`. It verified the 916 source hashes and prior kernel receipts of the weighted Bombieri–Vinogradov closure. Two additional modules, including `PrimeNumberTheoremAnd.Wiener`, were checked against the same PrimeNumberTheoremAnd revision used by that closure. [Verified distribution input](https://github.com/vincentkoc/solved-conjectures/pull/502) · [External dependency manifest](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/lake-manifest.json) · [Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/0f15a38c619298b5cd786d39a84dd4bb8997324c/PrimeNumberTheoremAnd/Wiener.lean)

The live DeepMind declaration matched the pinned source. The source issue and pull request state the original infinitude question. Searches of DeepMind and Open Math Agents for the source paper and the prefix-summation formulation found the statement work. The Left to Solve snapshot contained 29,297 records with no Lucas–Fibonacci sum match. The earlier notebook bounds are compared above. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement pull request](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

Set `ANALYTIC_ROOT` to the colon-separated directories containing the verified external sources and objects for the pinned Lean and mathlib versions. Set `FC` to the pinned Formal Conjectures checkout. From the notebook root, activate the external-dependent modules in a temporary snapshot and replay the endpoint. [External build](../1104.1579/PrescribedTerminalPrimes.md) · [Notebook replay](../../README.md#replay)

~~~sh
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/2211.10788"
for name in HosoyaArcMomentMass HosoyaArcSamplePacking HosoyaCenteredPrimeArcs \
  HosoyaFejerGridPartition HosoyaFejerGridSamples HosoyaFejerGridSandwich \
  HosoyaFejerRelativeArcBound HosoyaGoldenProgressionLaw HosoyaInverseLogPrimeCounts \
  HosoyaLargePrefixTables HosoyaMovingBankExceptions HosoyaMovingProgressionMass \
  HosoyaOrdinaryPrefixTables HosoyaPolylogArcWeights HosoyaPolylogClassMass \
  HosoyaPolylogTableMass HosoyaPowerModulusExceptions HosoyaPowerPrimePrecision \
  HosoyaPrecisionExceptions HosoyaPrefixClassCenter HosoyaPrefixPhaseBudget \
  HosoyaPrefixPowerSavings HosoyaPrimeBankDensity HosoyaPrimeFourierProjection \
  HosoyaPrimePrefixRemoval HosoyaPrimeResidueTables HosoyaPrimeRotationAtoms \
  HosoyaPrimeRotationBalls HosoyaPrimeRoundedDistribution HosoyaPrimeSparseValues \
  HosoyaProgressionPhaseMoments HosoyaRawPrefixArc HosoyaReducedArcMass \
  HosoyaRoundedResidueArc HosoyaShortArcGeometry HosoyaUniformArcEstimates \
  HosoyaUniformGoldenMoments HosoyaVaughanGoldenBudget HosoyaVaughanPhaseConvolutions \
  HosoyaVaughanRemainders HosoyaVaughanShortKernels; do
  cp "$topic/$name.lean.in" "$topic/$name.lean"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaInverseLogPrimeCounts
' sh "$ANALYTIC_ROOT" "$snapshot")
~~~

Codex assisted with the formalization.
