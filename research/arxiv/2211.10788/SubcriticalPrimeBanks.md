# Pointwise upper bounds below the square-root modulus

Write \(U_n=2F_n+F_{n+2}=F_n+L_{n+1}\). For a modulus \(M>0\) and a finite bank \(B\) of divisors of \(M\), let \(F_X(B)\) be the proportion of primes through \(X\) that pass every prescribed pair test and never equal \(U_n\). A test at \(q\) allows its own witnessing index. Let \(T(B,M)\) consist of the accepted residue pairs modulo \(M\) with first entry coprime to \(M\), and set \(R(B,M)=|T(B,M)|/(M\varphi(M))\). For every real \(\varepsilon>0\) and all sufficiently large \(X\), simultaneously for **every** \(M\le X^{1/2-\varepsilon}\) and every such bank,
\[
 F_X(B)\le (11200/\varepsilon)\,R(B,M).
\]
This is an unconditional one-sided estimate. The lower bound for surviving primes and the prime-value infinitude question remain open. Earlier two-sided relative estimates for growing power-sized moduli discard an exceptional set. The fixed-bank result gives the exact limiting density with \(M\) held fixed. [Pointwise theorem](HosoyaSubcriticalPrimeBanks.lean.in) · [Fixed banks](FixedPrimeCandidateDensity.md) · [Canonical conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching, Flórez, Luca, Mukherjee and Saunders](https://arxiv.org/abs/2211.10788)

For a prescribed residue pair \((r,s)\), write \(p=r+Mk\). In a further class \(k\equiv b\bmod D\), the rounded companion test is a translated interval of width \(1/M\) for the rotation by \(D\phi\). Approximation by a reduced rational of denominator \(q\le Q\) and the quadratic norm bound for \(\phi\) give \(Q+1\le(3D+1)q\). A complete block has discrepancy at most three. Positivity bounds the incomplete block by its full-block mass, which retains the factor \(1/M\). The resulting absolute error per residue for \(N\) indices is at most \(12(N+Q)/(Q+1)+Q/M+4\), uniformly for \(1\le D\le Q\). [Complete rational grid](HosoyaGoldenBlockDiscrepancy.lean) · [Incomplete block](HosoyaGoldenPrefixDiscrepancy.lean) · [Marked residue count](HosoyaMarkedCellFibres.lean.in)

The finite-sample version of the notebook's quadratic Selberg sieve excludes one class for each odd prime outside the divisors of \(M\). Chebyshev's lower bound normalizes by the total prime count. For \(z\ge10,\ X\le2^z,\ Mz^{16}\le\lfloor\sqrt X\rfloor\), the proof bounds the number of surviving false primes multiplied by \(M\varphi(M)\log(z+1)\) by \(175|T(B,M)|X\). Taking \(z=\lfloor X^{\varepsilon/16}\rfloor\) gives the pointwise estimate. [Finite-sample sieve](../1104.1579/CunninghamSelbergSieve.lean) · [Euler factors at omitted primes](HosoyaExcludedPrimeEulerCost.lean) · [Square-root budget](HosoyaSquareRootSieveBudget.lean.in)

An independent integer calculation checked 3,060 marked-residue discrepancies, including composite moduli and unsifted residue classes. A separate enumeration compared 83 divisor banks through \(X=100{,}000\), using the actual rounded successor, the orbit of \((1,4)\) modulo each divisor, and exact membership in \(U\).

An independent Lean 4.33.1 build and kernel replay checked 80 notebook modules. The comparison with the pinned source produced 53 named axiom reports, including two axiom-free declarations. All 408 reports used only `propext`, `Classical.choice` and `Quot.sound`. The replay verified 285 recursively resolved Formal Conjectures sources and 44 external inputs.

## Replay

Use the 29 Vaughan and 15 Wiener/Architect modules from the fixed-bank replay with its pinned Lean and mathlib versions. Set `ANALYTIC_ROOT` to their source and object directory and `FC` to the pinned Formal Conjectures checkout. Start in the notebook. [External input and pins](FixedPrimeCandidateDensity.md) · [Focused runner](../../README.md#replay)

~~~sh
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/2211.10788"
for name in \
  HosoyaFiniteBankPrimeSieve HosoyaFiniteCellPrimeSieve HosoyaGoldenProgressionLaw \
  HosoyaMarkedCellFibres HosoyaPrimeBankDensity HosoyaPrimeFourierProjection \
  HosoyaPrimeResidueTables HosoyaPrimeRotationAtoms HosoyaPrimeRotationBalls \
  HosoyaPrimeRoundedDistribution HosoyaPrimeSparseValues HosoyaProgressionPhaseMoments \
  HosoyaRoundedCellJumps HosoyaRoundedResidueArc HosoyaSquareRootSieveBudget \
  HosoyaSubcriticalPrimeBanks HosoyaUniformGoldenMoments HosoyaVaughanGoldenBudget \
  HosoyaVaughanPhaseConvolutions HosoyaVaughanRemainders HosoyaVaughanShortKernels; do
  cp "$topic/$name.lean.in" "$topic/$name.lean"
done
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaSubcriticalPrimeBanks
' sh "$ANALYTIC_ROOT" "$snapshot")
~~~

Codex assisted with the formalization.
