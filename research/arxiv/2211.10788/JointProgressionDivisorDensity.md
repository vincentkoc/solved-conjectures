# Joint prime divisors on Lucas–Fibonacci index progressions

Let \(U_n=2F_n+F_{n+2}\). Fix finitely many starting indices \(r_j\ge0\) and positive integer steps \(d_j\). For a prime \(p\), let \(H_j(p)\) mean that \(p\) divides at least one term \(U_{r_j+d_j k}\) with \(k\ge0\). Under the [uniform short-range coindex estimate](GlobalRankDivisorDensity.md), every fixed Boolean combination of the statements \(H_j(p)\) has a relative natural density among rational primes. This includes primes dividing a term on every selected progression, exactly one of them, or none. The same estimate applies to every finite family. The density is a limit of explicitly specified finite Galois averages. The numerical evaluation of that limit for individual progressions remains open here. [Joint density](HosoyaProgressionJointDensities.lean.in) · [Factorial Galois averages](HosoyaProgressionFactorialLimit.lean.in)

For \(p>11\), write \(z_p\) for the least positive index with \(p\mid F_{z_p}\). Put \(M_p=p-(5/p)\) and \(I_p=M_p/z_p\). The progression with offset \(r\) and step \(d>0\) has a hit exactly when the binary index form of degree \(dI_p\) and offset \(r\) has a projective root modulo \(p\). This equivalence includes the point at infinity. The return exponent on the progression is \(z_p/\gcd(z_p,d)= M_p/\gcd(M_p,dI_p)\). Applying the projective root-count formula gives the same coefficient test as the recurrence itself. These local results are unconditional. [Rank calculation](HosoyaProgressionRankIndices.lean) · [Coefficient reduction](HosoyaDecimatedDivisorCoordinates.lean) · [Exact local criterion](HosoyaDecimatedDivisorCriterion.lean)

For a fixed cutoff integer \(K>0\), collect the Dickson source polynomials of all degrees \(i\mid K\) and the monic normalizations of the progression polynomials of degrees \(i d_j\). For each source test, a full fibre of \(i\) roots means \(i\mid I_p\). When \(I_p\mid K\), the largest passing divisor in the divisibility order is exactly \(I_p\). For primes beyond the finitely many leading-coefficient divisors the normalized polynomial counts then detect the desired hits. The finite density is the fraction of automorphisms of the common rational splitting field whose fixed-root counts satisfy the prescribed Boolean rule. [Finite Galois law](HosoyaTruncatedProgressionLaw.lean.in) · [Identification on truncated coindices](HosoyaProgressionProfileAgreement.lean.in)

The short-range coindex estimate controls primes with a prime factor above \(Y\) in \(I_p\). For the finitely many primes \(q\le Y\), the previously proved density of \(q^{k+1}\mid I_p\) tends to zero with \(k\). Together these facts imply that for each prescribed error, the proportion of primes with \(I_p\nmid (Y!)^k\) eventually falls below it for some fixed \(Y,k\). Every larger factorial divisible by this cutoff inherits the bound. This gives the same limiting density both for actual prime counts and for the finite Galois fractions along factorial cutoffs. [Coindex tightness](HosoyaCoindexTightness.lean.in) · [Transfer estimate](HosoyaProgressionDensityTransfer.lean) · [All-level coindex densities](AllCoindexPrimeDensities.md)

Moree and Stevenhagen computed the unrestricted Lagarias prime-divisor density under GRH. Ching, Flórez, Luca, Mukherjee and Saunders ask whether infinitely many primes *equal* a sequence value. The divisibility theorem here leaves that question open. An independent modular calculation compared the full projective chart with the recurrence orbit at all 120 primes between 13 and 700, for twelve offsets and twelve positive steps each. All 17,280 tests agreed, including 6,791 hits. [Moree and Stevenhagen](https://arxiv.org/abs/math/9912253) · [Canonical problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching et al.](https://arxiv.org/abs/2211.10788) · [Earlier exact pointwise test](ProgressionDivisors.md)

## Verification and replay

Independent Lean 4.33.1 kernel replay checked 306 notebook modules. The audit matched all 39 named declarations, including the pinned prime-values predicate, the exact rational-prime estimate, the progression test and the finite Galois readout. Nine of the 1,102 axiom reports were axiom-free. The others used only `propext`, `Classical.choice` and `Quot.sound`. The 283 recursively resolved Formal Conjectures sources matched the pin. Source and kernel receipts qualified the external dependencies from the checked 522-module port. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Formal statement](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Arithmetic distribution and prime ideal sources](https://github.com/KitaKen1/simultaneous-primitive-roots/tree/bb3b4fff6bb0210a0f94fc535bf9adbf46ecc55a/lean)

Set `FC` to the pinned Formal Conjectures checkout and `PORT_LEAN` to the port’s Lean directory. From the notebook, run

~~~sh
(cd "$PORT_LEAN" && lake build SimultaneousPrimitiveRoots.Hooley.GRHMain \
  SimultaneousPrimitiveRoots.RealProgressionSieve \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.Prime.PrimeIdealTheorem \
  TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree.NaturalDensity)
snapshot=$(mktemp -d)
git archive HEAD scripts/replay-research research | tar -x -C "$snapshot"
topic="$snapshot/research/arxiv/2211.10788"
for name in HosoyaAllCoindexDensities HosoyaCoindexOrdinaryLaw HosoyaDoubleCoindexShares \
  HosoyaGlobalRankRanges HosoyaGlobalRankTail HosoyaInertRankWindow HosoyaRankProgressionSieve \
  HosoyaSplitCoindexShares HosoyaSplitObstructionRanges HosoyaSplitSourceTail HosoyaSplitTailProportion \
  HosoyaCoindexTightness HosoyaTruncatedProgressionLaw HosoyaProgressionProfileAgreement \
  HosoyaProgressionJointDensities HosoyaProgressionFactorialLimit; do
  cp "$topic/$name.lean.in" "$topic/$name.lean"
done
adapter="$snapshot/research/erdos/478/Erdos478NaturalDensity.lean"
cp "$adapter.in" "$adapter"
(cd "$FC" && lake env sh -ec '
  export LEAN_PATH="$1/.lake/build/lib/lean:$LEAN_PATH"
  export LEAN_SRC_PATH="$1/vendor:$1/ported:$1:$LEAN_SRC_PATH"
  python3 "$2/scripts/replay-research" HosoyaProgressionFactorialLimit
' sh "$PORT_LEAN" "$snapshot")
~~~

Codex assisted with the formalization.
