# Polynomial-root sieves in Green 43

Let \(0<\alpha<1\), and put \(x=N^\alpha\). For each prime \(x\le p<2x\), choose a residue \(a(p)\). Write \(U\) for the integers in \([1,N]\) that lie in at least one chosen class. Fix nonnegative integers \(d,h\). Suppose some nonzero \(F\in\mathbb Z[X]\) of degree at most \(d\), with coefficients bounded in absolute value by \(N^h\), satisfies \(F(a(p))=0\bmod p\) throughout the window. The polynomial may change with \(N\) and with the assignment. The roots may be selected independently at each prime.

* In the dyadic window, \(|U|\) has order \(N/\log N\), with constants depending only on \(\alpha,d,h\). The upper bound holds for every assignment. At \(\alpha=0.51\) the lower bound implies Green's \(N^{1-\varepsilon}\) estimate for every fixed \(\varepsilon>0\) on this class of assignments. [Dyadic theorem](Green43AlgebraicSieveRates.lean.in) · [unrestricted upper bound](Green43AlgebraicDyadicUpper.lean)
* In every fixed power window \([N^\alpha,N^\beta)\) with \(0<\alpha<\beta<1\), these assignments cover at least \(cN\) integers for all sufficiently large \(N\), where \(c>0\) depends only on \(\alpha,\beta,d,h\). It suffices that the primes in \((N^\alpha,N^{(\alpha+\beta)/2}]\) fit. Taking \(0.51\) and \(0.52\) gives the polynomial-root case of Green's linear variant. [Power-window theorem](Green43AlgebraicPowerSieve.lean) · [coefficient-height formulation](Green43AlgebraicLinearDensity.lean)
* With \(F(X)=\prod_{i=1}^d(X-b_i)\), each prime may choose a different one of the \(d\) integer residues \(b_i\). Polynomially bounded \(b_i\) give polynomially bounded coefficients. The theorem also applies to roots of polynomials that do not split over the integers.

Green formulates the arbitrary-assignment dyadic question in Section 4 of his paper on multiplicative functions. His problem list proposes positive density for the wider window. The hypothesis on \(F\) restricts both conclusions here. [Green, Section 4](https://arxiv.org/abs/1604.04481) · [Green, Problem 43](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.43) · [pinned declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/43.lean)

## Finite inequality

Take any subfamily \(S\) of the sieving primes on which the polynomial fits. Write \(D=\deg F\), and choose \(L\ge0\) bounding \(\log |F(n)|\) at the nonroots in \([1,N]\). Then

\[
  \sum_{p\in S}\left(\frac{N}{p}-1-D\right)\log p \ \le\ |U|L.
\]

At each nonroot the product of the distinct hitting primes divides \(|F(n)|\). Each residue class has at least \(N/p-1\) representatives in the interval. Removing all integer roots costs at most \(D\) representatives per prime. Summing over the remaining incidences proves the inequality even when many classes meet at one integer root. [Prime divisibility](Green43AlgebraicPrimeCharges.lean) · [finite capacity bound](Green43AlgebraicSieveCapacity.lean)

If \(2(D+1)p\le N\) throughout \(S\), \(\log |F(n)|\le H\log N\) at the nonroots, and \(\sum_{p\in S}(\log p)/p\ge\kappa\log N\), the explicit consequence is \(|U|\ge\kappa N/(2H)\) for \(N>1\) and \(H>0\). This allows arbitrary residues at all other primes. The wide-window proof sums mathlib's Chebyshev bounds over disjoint multiplicative bands. The dyadic proof uses the central-binomial prime population estimate formalized by **philipsaint** in the OMA proof for exponents below one half. [Partial-agreement estimate](Green43AlgebraicMatchedWeight.lean) · [power-window weight](Green43AlgebraicWindowWeight.lean) · [OMA prime-count input](https://github.com/lefttosolve2/open-math-agents/pull/791)

The related OMA reductions handle high-multiplicity points by hypothesis or bound the count from a global collision estimate. The polynomial calculation supplies a direct bound on the logarithmic incidence weight off its integer roots. [Dyadic high-multiplicity reduction](https://github.com/lefttosolve2/open-math-agents/pull/135221) · [wide-window collision reduction](https://github.com/lefttosolve2/open-math-agents/pull/16633) · [second-moment formalization](https://github.com/lefttosolve2/open-math-agents/pull/22430)

## Replay

Use Lean 4.33.1 at the Formal Conjectures pin above. Set `FC`, `NOTEBOOK` and `OMA` to the corresponding Git checkouts. The ordinary notebook modules contain the wide-window proof and the dyadic transfer. The supplemental module supplies the quantitative Bertrand input from an independently replayed OMA source. Materialize both inputs in a disposable directory.

```sh
work=$(mktemp -d)
git -C "$NOTEBOOK" archive HEAD research scripts/replay-research | tar -x -C "$work"
proof=proofs/Green43.green_43.variants.general_exponent_lt_half.lean
revision=340d7092b138c6aa34142df381cc1fb73da464c3
test "$(git -C "$OMA" rev-parse "$revision:$proof")" = 091d3c75b41d3fbd1a6ce40e4a6225e5633c806b
git -C "$OMA" show "$revision:$proof" > "$work/Green43PublishedDyadicPrimes.lean"
cp "$work/research/green/Green43AlgebraicSieveRates.lean.in" \
   "$work/research/green/Green43AlgebraicSieveRates.lean"
(cd "$FC" && lake env lean --root="$work" -DmaxHeartbeats=0 -DmaxRecDepth=10000 \
   -o "$work/Green43PublishedDyadicPrimes.olean" "$work/Green43PublishedDyadicPrimes.lean")
(cd "$FC" && lake env sh -c 'export RESEARCH_REPLAY_PATH="$1:$LEAN_PATH"
  unset LEAN_PATH
  exec lean --stdin' _ "$work") <<'LEAN'
import LeanChecker
#eval show IO Unit from do
  let some path ← IO.getEnv "RESEARCH_REPLAY_PATH" | throw (IO.userError "missing replay path")
  Lean.initSearchPath (← Lean.findSysroot) (System.SearchPath.parse path)
  replayFromImports `Green43PublishedDyadicPrimes
LEAN
(cd "$FC" && lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH" LEAN_SRC_PATH="$1:$LEAN_SRC_PATH"
  exec python3 "$1/scripts/replay-research" Green43AlgebraicSieveRates' _ "$work")
```

## Verification

Lean 4.33.1 independently rebuilt and kernel-replayed all 15 notebook modules. All 41 named axiom reports agreed across development objects, independent objects and the pinned host comparison. The original OMA source was separately compiled and kernel-replayed with ten named reports. The audits used only axioms among `propext`, `Classical.choice` and `Quot.sound`. The comparison checked both original Green predicates and each fitted restriction against the pinned declarations. It covered 282 upstream source files and 1,410 object components. A finite check exercised 224 instances, including 104 integer-root rows and 39 empty fitted-prime families.
