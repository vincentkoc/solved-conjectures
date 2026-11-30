# Double transitivity in dyadic Jones degrees

Let \(n=2^h\), where \(h\ge1\), and \(m\ge0\) with \(m\equiv2\pmod4\). The rational Galois group of
\[
     f(X)=m+X+\cdots+X^n
\]
acts doubly transitively on its \(n\) roots. In particular, this holds for every odd Jones parameter \(t\) with \(m=2(2^t+1)/3\). In the splitting field, each one-root field has no proper intermediate field over \(\mathbb Q\). Any two distinct roots generate a field of degree \(n(n-1)\) over \(\mathbb Q\). [Double transitivity](CunninghamJonesDoublyTransitiveRoots.lean) · [Root fields](CunninghamJonesDyadicRootSubfields.lean)

The existing dyadic factorization gives a monic irreducible \(Q\) over \(\mathbb Q_2\) of degree \(n-1\), from the binary factor \(X-1\). The complementary monic factor is therefore \(X-c\) for some \(c\in\mathbb Q_2\). Over a splitting field of \(Q\), local automorphisms fix \(c\) and take any other root to any other. Restricting these automorphisms to the global splitting field gives a subgroup of the stabilizer of \(c\) with the same transitivity. Global irreducibility makes every root conjugate to \(c\), giving transitivity on ordered pairs of distinct roots. This proof uses no primality condition on the odd part of \(m\). [Local factor](CunninghamJonesComplementaryDyadicFactor.lean) · [Restriction to the global splitting field](CunninghamJonesLocalStabilizer.lean) · [Earlier global irreducibility](CunninghamJonesPrimePowerDegrees.lean)

A doubly transitive action on at least two points is primitive, so each point stabilizer is a maximal proper subgroup. Under the Galois correspondence it fixes precisely the corresponding one-root field. Likewise the pointwise stabilizer of two distinct roots fixes the field they generate, and its index is the cardinality \(n(n-1)\) of the ordered-pair orbit. The result identifies these field degrees and stabilizers. It does not identify the entire Galois group. [Stabilizers and generated fields](CunninghamJonesGeneratedRootFields.lean)

As an independent finite check, for eight constants and each degree \(2,4,8,16,32\), direct modular arithmetic found a prime where the reduction had a simple linear factor and an irreducible residual factor of degree \(n-1\). Irreducibility was checked by finite-field powering and polynomial gcds. At \(m=342,\ n=32\), the prime \(557\) gave the linear root \(462\) and an irreducible factor of degree 31. These examples concern finite reductions. The theorem applies to every indicated \(m,h\).

Jones’s full polynomial conjecture and the two canonical integer prime-chain infinitude questions remain open. [Jones, §4](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned integer predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

Independent kernel replay on Lean 4.33.1 checked 57 notebook modules and all 27 named declarations. Of 151 axiom reports, two were axiom-free. The remaining reports used only `propext`, `Classical.choice` and `Quot.sound`. All 282 recursively resolved Formal Conjectures sources matched the pin.

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesDyadicRootSubfields)
~~~

Codex assisted with the formalization.
