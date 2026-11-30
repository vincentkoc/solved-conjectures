# Prime divisors at prime Lucas–Fibonacci indices

Let \(U_n=F_n+L_{n+1}=2F_n+F_{n+2}\) denote the upper Lucas–Fibonacci sequence. Consider the primes \(p\) dividing \(U_q\) for at least one prime \(q\). For all sufficiently large \(X\), these primes account for **less than \(81/250\)** of the primes up to \(X\). More generally their upper relative density is at most
\[
\frac{37333}{74556}
\prod_{\ell\ {\rm odd\ prime}}\left(1-\frac{2\ell}{\ell^3-1}\right).
\]
Both bounds include primes occurring at only one prime index. No hypothesis on GRH or large prime-index tails enters either theorem. Whether infinitely many values \(U_n\) are themselves prime remains open. [Density theorem](HosoyaPrimeIndexDivisorDensity.lean.in) · [Euler limit](HosoyaPrimeIndexEulerLimit.lean) · [DeepMind statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Original paper](https://arxiv.org/abs/2211.10788)

For \(p\ne5,11\), write \(z\) for the Fibonacci rank of apparition modulo \(p\) and \(o\) for the multiplicative order of a norm-one torus element with trace \(27/11\). For every \(k\), there are arbitrarily large indices with \(p\mid U_n\) and exactly \(k\) prime factors counted with multiplicity if and only if \(o\mid z\) and \(\Omega(z/o)<k\). At prime indices this is precisely \(o=z\). If a prime-index hit is isolated, the only possible prime index is \(z/o\). In particular, \(463\mid U_q\) for prime \(q\) exactly when \(q=29\). For a finite list of affine-index divisibility tests and any prescribed pattern of hits and misses, the ordinary frequency on prime inputs is the number of compatible reduced residue classes divided by the totient of the common period. [Order criterion](HosoyaPrimeIndexOrderCriterion.lean) · [Isolated example](HosoyaIsolatedPrimeExample.lean) · [Joint frequencies](HosoyaPrimeIndexProfileDensity.lean.in) · [Earlier infinitude of recurring divisors](https://github.com/vincentkoc/solved-conjectures/pull/133)

To bound the support, choose finitely many odd auxiliary primes. Input primes in this bank and the prime 2 account for only finitely many output prime divisors. At every remaining hit, coprimality of the input with an auxiliary prime forces the source and target Dickson preimage tests to agree in both directions at all powers of that auxiliary prime. Opposite disagreements at different depths are disjoint because the root tests are nested. Exchanging the two affine coordinates shows they have the same local mass. The odd-index norm identity imposes a further quadratic character condition at \(-11\). Averaging with the joint character at 5 and 11 gives the rational prefactor, and the nine auxiliary primes through 29 already suffice for the stated numerical bound. [Divisor obstructions](HosoyaPrimeIndexDivisorObstructions.lean) · [Character law](HosoyaSignedPrimeIndexRootLaw.lean) · [Finite product](HosoyaPrimeIndexEulerFactors.lean) · [Related two-generator density problem](https://arxiv.org/abs/math/9912253)

## Verification

A clean Lean 4.33.1 replay rebuilt and kernel-checked 162 notebook modules. All 283 transitive Formal Conjectures sources matched the campaign pin. The external imports used 197 source-verified TauCeti modules and the separately replayed 15-module PNT+ and Architect closure. The 725 axiom reports included all 86 named declarations in the comparison with the canonical prime predicate, the recurring and isolated index conditions, and the ordinary all-prime denominator. Three reports were axiom-free. The other reports used only `propext`, `Classical.choice` and `Quot.sound`. [TauCeti source](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean) · [Wiener source](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/blob/55270df807213fc3584523d09e0311d7dc073ff5/PrimeNumberTheoremAnd/Wiener.lean)

Earlier work identifies restrictions on prime *values* at prime inputs and subprogressions that share factors. The bounds here count output prime divisors with arbitrary cofactors, including divisors attained only once. Live searches covered the DeepMind issue and statement, Left to Solve, Open Math Agents and the personal notebook. [Prime-value filter](https://github.com/vincentkoc/solved-conjectures/pull/301) · [Subprogressions](https://github.com/vincentkoc/solved-conjectures/pull/309) · [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)

Use the pinned FC checkout, the compiled TauCeti port, and the compiled Wiener and Architect input on the same mathlib pin. Set `PORT_LEAN` to the port’s Lean directory and `WIENER_ROOT` to the directory containing the 15 selected external source and object modules. From the notebook root run

~~~sh
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/2211.10788"
for name in HosoyaPrimeIndexDivisorDensity HosoyaPrimeIndexProfileDensity; do
  cp "$topic/$name.lean.in" "$topic/$name.lean"
done
adapter="$snapshot/research/erdos/478/Erdos478NaturalDensity.lean"
cp "$adapter.in" "$adapter"
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$3:$1/.lake/build/lib/lean:$LEAN_PATH"
  export LEAN_SRC_PATH="$3:$1/vendor:$1/ported:$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaPrimeIndexDivisorDensity \
    HosoyaPrimeIndexProfileDensity HosoyaPrimeIndexOrderCriterion HosoyaIsolatedPrimeExample
' sh "$PORT_LEAN" "$snapshot" "$WIENER_ROOT")
~~~

Codex assisted with the formalization.
