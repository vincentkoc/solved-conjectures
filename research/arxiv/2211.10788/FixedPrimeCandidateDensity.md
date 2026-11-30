# Prime candidates passing fixed Lucas–Fibonacci pair tests

Write \(U_n=F_n+L_{n+1}\) and let \(C(a)\) be the prescribed rounded successor. For \(a>9\), \(C(a)\) is the nearest integer to \(\phi a\), where \(\phi=(1+\sqrt5)/2\). At each genuine upper value it returns \(C(U_n)=U_{n+1}\). A modulus \(q\) accepts \(a\) when some index \(n\) gives the simultaneous congruences \(U_n\equiv a,\ U_{n+1}\equiv C(a)\pmod q\). The index may depend on \(q\). [Companion](HosoyaRoundedCompanion.lean) · [Pair test](HosoyaCompanionNormDefect.lean)

For any fixed finite set \(B\) of primes, take the ordinary proportion among all primes \(p\le X\) which pass every test in \(B\) and do not occur anywhere in the upper sequence. As \(X\to\infty\), this proportion tends to the strictly positive product
\[
\prod_{q\in B}\frac{A_q}{q(q-1)}.
\]
Here \(A_q\) counts the distinct pairs \((U_n\bmod q,U_{n+1}\bmod q)\) with \(U_n\not\equiv0\bmod q\). The first \(q^2\) indices suffice to compute it. The empty bank has density one. The single test at 11 has density \(1/22\). Every prime \(q\) gives a factor at most \(4/q\), so a single suitably large prime makes the limiting proportion arbitrarily small. Each fixed bank still admits a positive density of false primes. [Exact product and positivity](HosoyaPrimeBankProduct.lean.in) · [Finite table and 11 certificate](HosoyaPrimeBankLocalTables.lean.in) · [Norm bound](HosoyaPrimeBankNormBound.lean.in)

The fixed-modulus input is a joint distribution theorem. For any \(M>0\), reduced \(r\) modulo \(M\), and any \(s\), primes \(p\equiv r\bmod M\) with \(\operatorname{round}(\phi p)\equiv s\bmod M\) have proportion \(1/(M\varphi(M))\) among all primes. The rounded residue is an open arc of length \(1/M\) on the unit circle; irrationality excludes ties for \(p>0\). A Chinese remainder argument gives the product. Genuine upper values and the finite corrections to the rounding rule cost zero prime density because \(2^n\le U_n^2\). For a fixed nonzero first coordinate, \(b^2-ab-a^2=\pm11\bmod q\) leaves at most four second coordinates. [Rounded residues](HosoyaRoundedResidueArc.lean.in) · [Prime count](HosoyaPrimeRoundedDistribution.lean.in) · [Sparse values](HosoyaPrimeSparseValues.lean.in)

The analytic proof treats the frequencies \(\alpha=(k\phi+b)/M\) with \(k,M>0\) and integral \(b\). The conjugate quadratic norm bounds \(\|h\alpha\|\) away from zero by \(1/(M(3k+M)h)\). Geometric sums control the short sums in Vaughan’s identity. Cauchy–Schwarz on short intervals and a dyadic decomposition control the bilinear remainder. The resulting von Mangoldt exponential sum has absolute value at most \(11X/(1+\lfloor\log_2 X\rfloor)\) for all sufficiently large \(X\) at each fixed frequency. Finite Fourier projection restricts to a reduced progression. The fixed-progression prime number theorem supplies its mass, and trigonometric approximation and a null-boundary argument pass to arcs. Equidistribution of irrational multiples of primes in fixed progressions is classical; Banks and Shparlinski discuss it in their work on Beatty sequences. [Spacing](HosoyaGoldenRotationSpacing.lean) · [Bilinear bound](HosoyaGoldenBilinearSums.lean) · [Vaughan estimate](HosoyaVaughanGoldenBudget.lean.in) · [Arc masses](HosoyaPrimeRotationBalls.lean.in) · [Banks and Shparlinski](https://arxiv.org/abs/0708.1015)

Direct enumeration through \(10^6\) found 3,588 false primes passing the single test at 11 among 78,498 primes. For \(B=\{2,3,5,7\}\) the table product gives \(4/15\); 20,858 false primes passed. For \(B=\{3,7,11,13\}\) the product gives \(7/2574\); 227 passed. The exact theorem keeps the bank fixed while \(X\) grows. The earlier recognition theorem chooses its prime band as a function of candidate height. Whether infinitely many \(U_n\) themselves are prime remains open. [Height-dependent recognition](RoundedCompanionPrimes.md) · [Pinned canonical conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching, Flórez, Luca, Mukherjee and Saunders](https://arxiv.org/abs/2211.10788)

Lean 4.33.1 rebuilt and independently kernel-replayed 82 notebook modules. Across 470 axiom reports, including the audit of 103 named declarations, every dependency was drawn from `propext`, `Classical.choice` and `Quot.sound`. One report was axiom-free. The 283 recursively resolved Formal Conjectures sources matched the pinned Git blobs. The same environment rebuilt and replayed the 29 Vaughan modules and the 15 Wiener and Architect modules used here. All 29 Vaughan sources matched the immutable Git tree. [Vaughan identity and bounds](https://github.com/kimihiro64/bombieri-vinogradov/tree/7a1748306e026825ed6a5555516cc2f28989b2ac/BombieriVinogradov) · [Fixed-progression PNT and dependency pins](../theta-sum/NATURAL-PRIME-MEAN.md)

The live DeepMind statement matched its pinned blob. Searches of DeepMind and Open Math Agents found the source issue and statement pull request. The Left to Solve snapshot contained 27,752 records with no match for the sequence. The prime distribution input is classical. The notebook applies it to the exact pair test, computes the local factors and removes the genuine sequence values from the count. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement pull request](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

Set `ANALYTIC_ROOT` to the directory containing the source files and corresponding compiled objects for the 44 external modules above, built with the pinned Lean and mathlib. The Vaughan roots are `BombieriVinogradov.Proof.VaughanIdentity.Main`, `BombieriVinogradov.Assembly.VaughanMeanValue.TypeITwo` and `BombieriVinogradov.Assembly.VaughanMeanValue.TypeIIBlock`. The fixed-progression root is `PrimeNumberTheoremAnd.Wiener`. Enable the transitive templates in a temporary notebook snapshot.

~~~sh
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/2211.10788"
for name in \
  HosoyaDetectorPrimeSupply HosoyaFiniteCompanionTest HosoyaGoldenProgressionLaw \
  HosoyaPrimeBankDensity HosoyaPrimeBankLocalTables HosoyaPrimeBankNormBound \
  HosoyaPrimeBankProduct HosoyaPrimeFourierProjection HosoyaPrimeResidueTables \
  HosoyaPrimeRotationAtoms HosoyaPrimeRotationBalls HosoyaPrimeRoundedDistribution \
  HosoyaPrimeSparseValues HosoyaProgressionPhaseMoments HosoyaRobustCompanionPrimes \
  HosoyaRoundedResidueArc HosoyaVaughanGoldenBudget HosoyaVaughanPhaseConvolutions \
  HosoyaVaughanRemainders HosoyaVaughanShortKernels; do
  cp "$topic/$name.lean.in" "$topic/$name.lean"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaPrimeBankNormBound
' sh "$ANALYTIC_ROOT" "$snapshot")
~~~

Codex assisted with the formalization.
