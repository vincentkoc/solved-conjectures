# Square classes in mixed Lucas–Fibonacci windows

Write \(U_n=F_n+L_{n+1}\) and \(V_n=F_n+L_{n-1}\). A site specifies one of the two sequences and a nonnegative offset. Fix a finite set \(A\) of distinct sites. For **every sufficiently large starting index** \(m\), the following statements hold simultaneously.

- At most eight subsets of \(A\), including the empty subset, have square product. More generally, at most eight subsets have any prescribed set of primes of odd valuation in their product. This bounds the defect of the square-class rank by three.
- At least \(|A|-3\) sites admit pairwise distinct primes, each of odd valuation in its assigned term. On a single diagonal, at least \(|A|-2\) different primes occur with odd valuation.
- A nonempty subset whose upper count, lower count and sum of offsets are all even has nonsquare product. Thus two square subsets with the same three parity bits must coincide. [Three-bit bound](HosoyaMixedWindowSquareRank.lean) · [Distinct prime witnesses](HosoyaMixedBankPrimeMatching.lean) · [Parity criterion](HosoyaNeutralSubproductTail.lean)

The threshold can depend on the site set. This extends the fixed-width mirror argument to mixed, asymmetrically placed sites. The earlier dyadic theorem obtains full independence for growing windows away from an exceptional set of starts. The infinitude of primes among the \(U_n\) remains open. [Mirror products](PointwiseMirroredSquareClasses.md) · [Dyadic windows](SquareClassWindows.md) · [Pinned upper sequence and prime-values conjecture](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Ching, Flórez, Luca, Mukherjee and Saunders](https://arxiv.org/abs/2211.10788)

## Proof

Work on each parity of the start, with \(T=\varphi^{2j}\) and conjugate \(T^{-1}\) in \(\mathbb Q(\sqrt5)\). Every site contributes \(aT+\bar a/T\). The consecutive-value determinant for two distinct sites stays nonzero, so their quadratics \(aX^2+\bar a\) are coprime. Each has two simple roots. The product \(P\) of a nonempty selection is therefore nonsquare as a polynomial. When all three parity bits vanish, the selection has size \(2r\) and \(P\) has degree \(4r\) with a positive square leading coefficient. [Binet coefficients](HosoyaMixedGoldenAmplitudes.lean) · [Determinant](HosoyaMixedAmplitudeDeterminant.lean) · [Quadratic factors](HosoyaGoldenQuadraticBank.lean) · [Leading coefficient](HosoyaMixedParityLeadingTerm.lean)

Successive cancellation gives a polynomial \(q\) of degree \(2r\) for which \(\deg(P-q^2)<2r\). Then \(\sqrt{P(T)}-q(T)\to0\) at the positive real embedding. In \(q(T)/T^r\), complete each positive power \(bT^k\) to its trace by adding \(\bar bT^{-k}\). These traces have bounded denominators by the integral Fibonacci recurrence. After reflection, the normalized polynomial is a fixed real translate of one rational lattice. An integer square value forces exact equality with that reflected polynomial at every sufficiently late such input, by discreteness. Infinitely many square inputs would then make \(P\) a polynomial square. [Polynomial part](../1104.1579/CunninghamJonesSquareRootAtInfinity.lean) · [Trace lattice](HosoyaGoldenTraceLattice.lean) · [Reflection](HosoyaGoldenReflectedPart.lean) · [Orbit rigidity](HosoyaGoldenOrbitSquareRigidity.lean)

If two subsets have equal odd-prime patterns and equal parity bits, their symmetric difference is parity-neutral and its product is a square. This proves injectivity. Counting patterns gives the rank bounds. Applying Hall's theorem to the odd-prime sets with three additional labels gives distinct representatives and leaves at most three sites without an assigned prime. [Symmetric differences](HosoyaFiniteParityPatterns.lean) · [Counting](HosoyaMixedWindowSquareRank.lean) · [Matching](HosoyaMixedBankPrimeMatching.lean)

An independent finite check used offsets 0 through 4 on both diagonals and the 121 physical starts from 2 through 122. Of 123,783 nonempty subproducts, exactly one parity-neutral selection was square: \(U_3U_7V_3V_5=9\cdot60\cdot5\cdot12=180^2\). Lean verifies this equality. The finite range supplies no threshold for other site sets. [Checked example](HosoyaMixedBankPrimeMatching.lean)

Lean 4.33.1 rebuilt and independently kernel-replayed 19 notebook modules. All 282 recursively resolved upstream sources matched the pinned revision. The comparison checked the published prime-value declaration, both diagonal formulas and the precise eventual statements. The 92 named declarations appeared among 129 axiom reports. Five reports were axiom-free and the rest used only `propext`, `Classical.choice` and `Quot.sound`.

The live DeepMind source matched the pinned statement. The DeepMind and Open Math Agents issue and PR searches and 29,474 Left to Solve records returned no matching mixed-window theorem. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/8155) · [Statement PR](https://github.com/google-deepmind/formal-conjectures/pull/8156) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" HosoyaMixedBankPrimeMatching)
~~~

Codex assisted with the formalization.
