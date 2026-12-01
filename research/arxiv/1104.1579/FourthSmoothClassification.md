# Jones’s fourth parameter at every 5-smooth successor

For every positive degree \(j\) whose successor \(j+1\) has no prime divisor larger than five,
\[
  342+x+\cdots+x^j\text{ is irreducible over }\mathbb Q
  \quad\Longleftrightarrow\quad j\ne9.
\]
The exceptional degree has root \(-2\). This proves Jones’s Conjecture 4.1 for \(k=6,7\), \(t=9\), on this entire family of degrees. It includes all mixed powers of \(2,3,5\). Degrees outside this family and the two integer-chain infinitude statements are still open in general. Mathlib’s \(\mathrm{smoothNumbers}(6)\) uses the strict cutoff \(p<6\). [Classification](CunninghamJonesFourthSmoothClassification.lean) · [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Earlier exponent box](FourthSmoothPeriods.md)

## Folding the cyclic coefficients

Let \(N=j+1\). The earlier degree restriction reduces a possible factorization, apart from \(j=9\), to \(30\mid N\). Its two monic factors then have constant terms 18 and 19. Reverse the second and multiply by the first to obtain a polynomial \(g\). Its endpoints are 18 and 19. Subtract one from each of its \(N\) coefficients to form \(H\) in \(\mathbb Z[\mathbb Z/N]\). It satisfies \(HH^*=341^2\) and the sum of its coefficients is 341. At every such smooth \(N\), 961 is a common power of 11 and 31. Its multiplier action translates \(H\). The sum determines the sign, and the first moment supplies a center \(C\) because 341 is invertible modulo \(N\). [Signed multiplier](CunninghamJonesCyclicMultiplierTranslation.lean) · [Center](CunninghamJonesAffineCoefficientCenter.lean) · [Principal powers](CunninghamJonesPrincipalProgressions.lean)

Put \(w=\gcd(N,960)\) and \(D=N/w\). The powers of 961 contain every \(1+960u\) modulo \(N\). Thus the orbit of \(z\) about \(C\) contains the entire additive coset generated from \(z\) by the step \(960(z-C)\). Its length is \(r_z=D/\gcd(D,z-C)\), and \(H\) is constant on it. If \(s\mid r_z\), every point in the fibre of \(z\) modulo \(N/s\) therefore has coefficient \(H_z\). The quotient coefficient is \(sH_z\). The quotient also satisfies the scalar norm identity, so \(r_z|H_z|\le341\). More generally, any distinct marked residues in this quotient with \(s\mid r_z\) use a combined square budget of 116,281. The quotient square-sum identity is the classical intersection-number calculation for circulant weighing matrices. [Coset invariance](CunninghamJonesSmoothOrbitCosets.lean) · [Coefficient sums](CunninghamJonesCompressedCoefficients.lean) · [Marked squares](CunninghamJonesCompressedMarkBudget.lean) · [Arasu, Gordon and Zhang, Lemma 2.5](https://www.riversideresearch.org/uploads/2021ArasuGordonZhang-Reprint-CWPaper.pdf)

The reflected product determines \(19x+18y\) for the next pair of endpoint coefficients \(x,y\). Test its integral solutions against the individual orbit bounds and the remaining quotient budget. The tests descend to divisors of \(D\), allowing the same certificate at every multiple of the listed period. The first four periods below use both ends of the polynomial. The last three fail already at \(H_0=17,\ H_{-1}=18\). [Bounds for the witness](CunninghamJonesSmoothSuccessorBudget.lean) · [Descent](CunninghamJonesFoldedSubperiods.lean) · [Completeness of the search](CunninghamJonesFoldedPrefixPath.lean) · [Seven kernel certificates](CunninghamJonesSevenFoldCertificates.lean)

| Divisor of \(D\) | Marked positions at each end | Chosen fibre size |
| --- | ---: | --- |
| 9 | 19 | 9 |
| 15 | 13 | 15 |
| 20 | 20 | 20 |
| 24 | 21 | 12 at centers 9 and 21 modulo 24, otherwise 24 |
| 25, 27, 32 | 1 | The listed divisor |

After applying the width condition \(2n\le w\) and the three completed one-prime rays, the box of 336 exponent triples leaves thirteen mixed degrees. Nine are prime degrees and satisfy earlier Frobenius or common-order tests. At \(299,1199,5759\), reduction modulo 19 forces the degree of the constant-18 factor to be even. Its signed constant term, evaluated using the complementary modulus, forces the same degree to be odd. At \(9599=29\cdot331\), reductions modulo 3 and 19 put both degrees in the classes \(0,28\bmod165\), whose sums exclude 9599. [Box calculation](CunninghamJonesSmoothBoxCertificate.lean) · [Nine prime degrees](CunninghamJonesSmoothMixedPrimeDegrees.lean) · [Four semiprimes](CunninghamJonesSmoothMixedSemiprimes.lean)

## Verification

A separate search solved the coefficient equation directly and exhausted 5,608, 221, 1,281, and 1,491 states for periods 9, 15, 20, and 24 respectively. It also compared all 74,700 position orbits on the 43 smooth multiples of thirty through 5,000 with their predicted cosets. The pinned and live DeepMind files agreed. The exact-length predicates demand prime prefix terms and a nonprime next term. The present theorem concerns irreducibility in the related polynomial construction. The duplicate searches included the arXiv identifier, the fourth parameter, smooth successors, and the released and pending notebook proofs. [Canonical source](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean) · [Source issue](https://github.com/google-deepmind/formal-conjectures/issues/4755) · [Open Math Agents](https://github.com/lefttosolve2/open-math-agents)

Lean 4.33.1 rebuilt and independently kernel-replayed all 70 notebook modules. The 246 axiom reports covered 86 named comparisons. Twelve reports were axiom-free and the others used only `propext`, `Classical.choice`, and `Quot.sound`. All 282 recursively resolved Formal Conjectures sources matched the pin.

From the pinned Formal Conjectures Lake environment, pass `CunninghamJonesFourthSmoothClassification` to the [focused notebook replay](../../README.md#replay).

Codex assisted with the formalization.
