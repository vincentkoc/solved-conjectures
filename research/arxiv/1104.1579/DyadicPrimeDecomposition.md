# Prime ideals above two in Jones root fields

For odd \(t\ge3\), put \(m=2(2^t+1)/3\). Given \(h\ge1\), let \(K=\mathbb Q[X]/(m+X+\cdots+X^{2^h})\). There are exactly two primes of \(\mathcal O_K\) above 2. Both have residue degree one. Their ramification indices are 1 and \(2^h-1\). For \(h=1\) both primes are unramified. The construction uses the existing irreducibility theorem in dyadic degrees to obtain the field for every indicated \(t,h\). [Field theorem](CunninghamJonesDyadicFieldSplitting.lean) · [Prime ideals and their invariants](CunninghamJonesDyadicPrimeIdeals.lean)

More generally, take \(m=4a+2\) and any \(j>0\). If a monic integer factor \(F\) of \(m+X+\cdots+X^j\) is irreducible over \(\mathbb Q\), its integral root \(\theta\) in \(\mathbb Q[X]/F\) generates a power order with odd conductor exponent. This assertion also covers factors of a reducible Jones polynomial. Multiplying the test polynomial by the complementary factor transfers the coefficient criterion modulo two to the factor. A common denominator for a finite integral basis gives a nonzero integer in the conductor. Saturation under division by two then forces its least positive integer to be odd. [Factor criterion](CunninghamJonesDivisorSaturation.lean) · [Integral roots of the factors](CunninghamJonesFactorRootFields.lean) · [Conductor argument](CunninghamJonesSaturatedConductor.lean)

If the entire polynomial is the minimal polynomial of an integral primitive generator, write \(j=2^h d\) with \(d\) odd. The primes above two correspond to the distinct binary factors. Each residue degree is the degree of its factor and its ramification index is the multiplicity. For binary factor \(g\) the latter is
\[
 [g=X]+2^h[g\mid X^d-1]-[g=X-1].
\]
The odd conductor exponent discharges the index hypothesis of the Kummer–Dedekind theorem. In dyadic degree the reduction is \(X(X-1)^{2^h-1}\), which gives the two primes in the first paragraph. [General count and multiplicities](CunninghamJonesKummerDecomposition.lean) · [Kummer–Dedekind in the pinned mathlib](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/NumberField/Ideal/KummerDedekind.lean)

The results determine splitting in the displayed number fields. Jones’s full polynomial irreducibility conjecture and DeepMind’s integer prime-chain infinitude questions remain open. [Jones, §4](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned integer predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

A separate computation checked 1,600 mod-four Dedekind tests, including 780 with repeated binary factors, and 323 binary factor exponents. On Lean 4.33.1 the independent kernel replay checked 80 notebook modules and 37 named declarations. Two of the 200 axiom reports were axiom-free. The rest used only `propext`, `Classical.choice` and `Quot.sound`. All 282 recursively resolved Formal Conjectures sources matched the pin. The comparison unfolded both exact chain predicates and the two-prime decomposition with its residue degrees and ramification indices.

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesDyadicFieldSplitting)
~~~

Codex assisted with the formalization.
