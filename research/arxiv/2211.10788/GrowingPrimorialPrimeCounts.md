# False prime candidates under a growing primorial

Write \(U_n=F_n+L_{n+1}\), and let \(M_y=\prod_{p\le y}p\). A prime \(a\le X\) passes the test if its prescribed pair \((a,b(a))\) agrees with \((U_n,U_{n+1})\) modulo \(M_y\) for some single index \(n\). Here \(b\) is the rounded golden-ratio companion, with its finite initial corrections. Count a passing prime only when \(a\) is outside the entire sequence \(U\), and call this count \(P_y(X)\). [Companion and finite counts](HosoyaSynchronizedFiniteCounts.lean.in) · [Orbit and exceptions](HosoyaMovingBankExceptions.lean.in)

For every natural-valued \(y(X)\to\infty\) with \(y(X)\le K\log\log X\) eventually for a fixed real \(K\),
\[
 \lim_{X\to\infty} \frac{1}{y(X)}
     \log\!\left(\frac{P_{y(X)}(X)}{\pi(X)}\right)=-2 .
\]
The proportion is positive for all sufficiently large \(X\). The cutoff and sample size grow together in this limit. The [fixed-cutoff result](SynchronizedPrimeWitnesses.md) first takes the sample limit for each \(y\). The half-logarithmic cutoff theorem gives an upper bound for prime candidates at larger cutoffs. Here the matching lower bound for primes gives the exponent on the finer scale \(y(X)\). [Half-logarithmic cutoff](HalfLogPrimeWindow.md) The canonical conjecture concerns infinitely many distinct primes that **are** values of \(U\), and remains open. [Moving limit](HosoyaMovingPrimorialExponent.lean.in) · [Pinned DeepMind statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching, Flórez, Luca, Mukherjee and Saunders](https://arxiv.org/abs/2211.10788)

## A uniform count for finite tables

For any fixed \(a\), one threshold in \(X\) works for every positive \(M\le(1+\lfloor\log_2 X\rfloor)^a\) and every finite bank of moduli dividing \(M\). Take \(A\) to be the number of accepted residue pairs modulo \(M\) whose first coordinate is coprime to \(M\). Put \(R=A/(M\varphi(M))\). The proportion of all primes through \(X\) that pass the bank and are outside \(U\) lies between \(R/32768\) and \(390R\). Taking the bank \(\{M_y\}\) gives the moving limit from the known logarithmic asymptotic of \(R\). [Finite bank theorem](HosoyaPolylogBankCounts.lean.in) · [Primorial rate](HosoyaSynchronizedExponent.lean.in)

The rounded condition on the second coordinate is an open arc of radius \(1/(2M)\). Its endpoints are avoided by irrationality. Projecting the von Mangoldt weights to one reduced residue class gives a positive measure. Ordinary weighted Bombieri–Vinogradov bounds its total mass uniformly. Vaughan's identity and the quadratic irrationality estimate control the nonconstant Fourier coefficients through \(32M\) with any prescribed power of the logarithm. [Progression mass](HosoyaPolylogClassMass.lean.in) · [Uniform moments](HosoyaUniformGoldenMoments.lean.in) · [Rounded arcs](HosoyaPolylogTableMass.lean.in)

A flat trigonometric polynomial gives the upper arc bound. For the lower bound, take triangular coefficients of width \(32M\). Outside the arc the factor \(\lvert1-z\rvert\) controls the polynomial through its first difference. Its total squared coefficient mass and the squared mass of its differences give a positive lower bound inside the arc. Summation over disjoint cells, removal of higher prime powers and the sparse genuine \(U_n\), and the prime number theorem give the ordinary prime count. Classical work of Banks and Shparlinski supplies the context for exponential sums over primes in Beatty sequences. [Arc comparison](HosoyaUniformArcEstimates.lean.in) · [Removing weights](HosoyaUniformPrimeWeights.lean) · [Banks and Shparlinski](https://arxiv.org/abs/0708.1015)

At \(X=10^6\) there are 78,498 primes. Direct enumeration of the full pair orbit modulo \(M_y\) gives 78,488, 15,773, 634, 9 and 2 false prime candidates for \(y=3,5,7,11,13\) respectively. These counts use the initial corrections and remove every true value through \(X\).

Lean 4.33.1 independently rebuilt and kernel-replayed 102 notebook modules against 285 Formal Conjectures sources at the pinned revision. The replay recorded 469 axiom reports covering all 77 named declarations. Three reports were axiom-free. The others used only `propext`, `Classical.choice` and `Quot.sound`. It verified the 916 source hashes and prior kernel receipts of the weighted Bombieri–Vinogradov closure. Two additional modules, including `PrimeNumberTheoremAnd.Wiener`, were checked against the same PrimeNumberTheoremAnd revision used by that closure. [Verified distribution input](https://github.com/vincentkoc/solved-conjectures/pull/502) · [External dependency manifest](https://github.com/kimihiro64/bombieri-vinogradov/blob/7a1748306e026825ed6a5555516cc2f28989b2ac/lake-manifest.json) · [Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/0f15a38c619298b5cd786d39a84dd4bb8997324c/PrimeNumberTheoremAnd/Wiener.lean)

Set `ANALYTIC_ROOT` to the colon-separated directories containing the verified external sources and objects for the pinned Lean and mathlib versions. Set `FC` to the pinned Formal Conjectures checkout. From the notebook root, activate the external-dependent modules in a temporary snapshot and replay the endpoint. [External build](../1104.1579/PrescribedTerminalPrimes.md) · [Notebook replay](../../README.md#replay)

~~~sh
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/2211.10788"
for name in \
  HosoyaArcMomentMass HosoyaArcSamplePacking HosoyaCenteredPrimeArcs \
  HosoyaGoldenProgressionLaw HosoyaMovingBankExceptions HosoyaMovingPrimorialExponent \
  HosoyaMovingProgressionMass HosoyaPolylogArcWeights HosoyaPolylogBankCounts \
  HosoyaPolylogClassMass HosoyaPolylogTableMass HosoyaPrimeBankDensity \
  HosoyaPrimeBankProduct HosoyaPrimeErrorBudget HosoyaPrimeFourierProjection \
  HosoyaPrimeResidueTables HosoyaPrimeRotationAtoms HosoyaPrimeRotationBalls \
  HosoyaPrimeRoundedDistribution HosoyaPrimeSparseValues HosoyaPrimorialPrimeMass \
  HosoyaProgressionPhaseMoments HosoyaReducedArcMass HosoyaRoundedCellPacking \
  HosoyaRoundedCellSpacing HosoyaRoundedResidueArc HosoyaShortArcGeometry \
  HosoyaSynchronizedExponent HosoyaSynchronizedFiniteCounts HosoyaSynchronizedTables \
  HosoyaUniformArcEstimates HosoyaUniformGoldenMoments HosoyaVaughanGoldenBudget \
  HosoyaVaughanPhaseConvolutions HosoyaVaughanRemainders HosoyaVaughanShortKernels; do
  cp "$topic/$name.lean.in" "$topic/$name.lean"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaMovingPrimorialExponent
' sh "$ANALYTIC_ROOT" "$snapshot")
~~~

Codex assisted with the formalization.
