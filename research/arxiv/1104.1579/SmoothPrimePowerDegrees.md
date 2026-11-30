# Jones polynomials in smooth and prime-power degrees

For an odd integer \(t\ge3\), write \(P_{t,j}(X)=2(2^t+1)/3+\sum_{i=1}^jX^i\). Let \(H\colon\mathbb N\to\mathbb N\) satisfy \(H(t)^3/t\to0\). Among odd parameters \(3\le t\le T\), the proportion for which **every** \(P_{t,q^e}\) below the following cutoff is irreducible over \(\mathbb Q\) tends to one under the following conditions.
\[
q\text{ an odd prime},\quad \operatorname{ord}_{q^2}(2)=q(q-1),\quad e\ge1,\quad q^e\le H(t).
\]
The density statement quantifies over all eligible primes at once. It requires no monotonicity of \(H\) and no assumption on how many primes satisfy the order test. For instance it applies to \(q=3\) and all \(3^e\le t^{1/3}/\log t\) for sufficiently large \(t\). [Density theorem](CunninghamJonesFullDegreeDensity.lean) · [Order test and cyclotomic factors](CunninghamJonesFullOrderLayers.lean)

The proof counts exceptional pairs of degrees and parameters. At odd degree \(j\), the discriminant used in the dyadic factor count is odd, so precision one suffices. At \(j=q^e\) the reduction \(X(X^j-1)\) has \(e+2\) irreducible factors over \(\mathbb F_2\). The order test modulo \(q^2\) forces every cyclotomic layer \(\Phi_{q^a}\) to remain irreducible. This bounds the individual cost by \(64(1+\lfloor\log_2T\rfloor)(j+2)^2\,2^e\). For degrees up to \(J=u^4\), the total weight from first powers is at most \(2\pi(J)\). Higher powers have total weight at most \(36u^3\). For \(q\ge16\) there are at most \(u^2\) possible bases and the geometric sum of weights per base is at most \(2u\). Chebyshev's upper bound pays for the logarithm on dyadic scales. [Precision bound](CunninghamJonesConjugateMaskPacking.lean) · [Tower sum](CunninghamJonesFullTowerPacking.lean) · [All eligible bases](CunninghamJonesFullDegreeCount.lean) · [Dyadic estimate](CunninghamJonesFullDegreeGrid.lean)

## Arbitrary fixed odd support

For any fixed odd \(D>1\), put \(C_D=16+4D+(2^{\varphi(D)}-1)\tau(D)\), where \(\tau\) counts divisors and \(\omega\) counts distinct prime factors. A density-one set of odd \(t\) has \(P_{t,j}\) irreducible simultaneously for every \(j\mid D^E\) with
\[
4 C_D(E+1)^{\omega(D)}\le\lfloor\log_2t\rfloor.
\]
For a single fixed odd prime \(q\), all degrees \(q^e\) with \((q^e)^{8C_q}\le t\) are covered, including bases that fail the full-order test. If \(N(D,E,T)\) counts exceptional pairs with \(j\mid D^E,\ t\le T\), the finite bound is \((1+\lfloor\log_2T\rfloor)2^{C_D(E+1)^{\omega(D)}}\). The factor count uses \(d\mid r(2^s-1)\) whenever \(d\) is odd, every prime dividing \(d\) divides \(2^s-1\), and \(d\mid2^r-1\), with \(r,s>0\). [Prime-power lifting](CunninghamJonesSmoothOrders.lean) · [Cyclotomic bound](CunninghamJonesCyclotomicLayerCounts.lean) · [Divisor count](CunninghamJonesSmoothDegreeBoxes.lean) · [Exceptional pairs](CunninghamJonesSmoothTowerBudget.lean) · [Moving window](CunninghamJonesMovingPrimePowers.lean) · [Density among odd parameters](CunninghamJonesTypicalPrimePowers.lean)

Jones uses irreducibility in a polynomial construction for prime chains. DeepMind's two declarations ask for infinitely many prime seeds of each prescribed positive exact length in the corresponding affine recurrence. The results here concern irreducibility. The earlier notebook treats the reverse averaging order, as well as particular families of degrees and parameters. [Jones's paper](https://arxiv.org/abs/1104.1579) · [Pinned DeepMind predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Earlier prime-power average](https://github.com/vincentkoc/solved-conjectures/pull/889) · [Ternary specialization](https://github.com/vincentkoc/solved-conjectures/pull/312)

Direct binary polynomial factorization agreed with the Frobenius calculation on 256 odd degrees through 511, totaling 2,444 irreducible factors. Among the 302 odd primes through 2,000, 117 passed the square-order test. Direct modular orders verified 148 associated prime-power factor counts through degree 20,000.

Lean 4.33.1 independently rebuilt and kernel-replayed 43 notebook modules. The replay printed 170 axiom reports, including all 63 named declarations in the comparison audit. Three reports were axiom-free. The others used only `propext`, `Classical.choice`, and `Quot.sound`. All 282 compiler-resolved Formal Conjectures sources matched their pinned Git blobs. The live canonical file matched the pin at the duplicate check. The associated DeepMind issue and PRs formalize the integer-chain question. The corresponding Left to Solve entries concern reductions of those declarations and OEIS statements. Open Math Agents returned no matching prime-power-degree result. [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesTypicalPrimePowers CunninghamJonesFullDegreeDensity)
~~~

Codex assisted with the formalization.
