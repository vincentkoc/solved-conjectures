# The dyadic Jones power order is integrally closed in its rational algebra

For \(m\equiv2\bmod4\) and \(j\ge1\), put \(P=m+X+\cdots+X^j\), \(K=\mathbb Q_2[X]/(P)\), and let \(x\) denote the residue of \(X\). Then the integral closure of \(\mathbb Z_2\) in \(K\) equals \(\mathbb Z_2[x]\). The degree-\(j\) polynomial may factor over \(\mathbb Q_2\). This equality is an assertion about the full quotient algebra, encompassing all its field factors. For every odd Jones parameter \(t\), the constant \(2(2^t+1)/3\) satisfies the required congruence. [Dyadic power order](CunninghamJonesMonogenicDyadicOrder.lean) · [Jones’s Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7)

For \(W\in\mathbb Z[X]\) and \(s\ge0\), every dyadic root \(z\) of \(P\) satisfies \(|W(z)|_2\le2^{-s}\) exactly when every coefficient of the monic remainder of \(W\) on division by \(P\) is divisible by \(2^s\). The converse direction applies simultaneously to all coefficients. The proof also treats polynomials over \(\mathbb Q_2\) of degree below \(j\). If all their root values have norm at most one, every coefficient lies in \(\mathbb Z_2\). For \(j=4\) and \(W=X(X-1)\), each root value has norm strictly below one and some root value has norm strictly between \(1/2\) and one. Thus this integral threshold test accommodates fractional root valuations. [Remainder criterion](CunninghamJonesDyadicRootContent.lean) · [Dyadic coefficients](CunninghamJonesLocalDenominatorBounds.lean) · [Quartic example](CunninghamJonesFractionalQuarticNorms.lean)

## Proof

Write \(j=2^h d\) with \(d\) odd. For each irreducible binary residue \(g\) of multiplicity \(e>1\), choose a root of its local factor. An integral lift \(G\) of \(g\) satisfies \(|G(z)|_2^e=1/2\). For \(g=X-1\), repeated multiplicity gives \(4\mid j\), and evaluating the full polynomial at one gives \(v_2(m+j)=1\). For the other repeated residues, \(g\) divides \(X^d-1\) simply. Its cofactor has unit norm, so the previous radius for \(z^d-1\) also gives the radius of \(G(z)\). [Repeated residues](CunninghamJonesDyadicMultiplicityCases.lean) · [Comparison of lifts](CunninghamJonesSimpleResidualRadii.lean)

If \(g^e\) fails to divide the reduction of \(W\), write that reduction as \(g^k V\), with \(k<e\) and \(g\nmid V\). At the chosen root its value then has norm greater than \(1/2\). This proves divisibility by every primary power when all root values have norm at most \(1/2\). For degree below \(j\), the reduction must vanish. Dividing the coefficients by two and repeating proves the all-powers assertion. The finite coefficient lifts preserve degree. Clearing a common denominator transfers the criterion to \(\mathbb Q_2\). Every integral class in the quotient takes integral values at each root because evaluation preserves its monic integral equation. Applying the coefficient criterion to its monic remainder places the class in the power order. [Primary-power test](CunninghamJonesPrimaryRootSaturation.lean) · [Descent](CunninghamJonesRootContentDescent.lean) · [Finite coefficient lifts](CunninghamJonesDyadicCoefficientLifts.lean)

An independent exact computation tested whether \(W(x)/2\) has integral characteristic polynomial by applying Newton’s identities to its multiplication matrix. All 8,688 checks passed for degrees one through ten and constants \(2,6,10,14\), including every binary coefficient vector in each degree and additional even shifts. The local order theorem does not decide global irreducibility over \(\mathbb Q\). Both pinned integer prime-chain infinitude questions remain open. [Canonical predicates](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

A source comparison and an independent kernel replay on Lean 4.33.1 checked 64 notebook modules and 54 named declarations. Of the 186 axiom reports, two were axiom-free. The others used only `propext`, `Classical.choice` and `Quot.sound`. All 282 recursively resolved Formal Conjectures sources matched `f606af160664c5a10952e9a957b100a1cd45bbeb`. The comparison used the upstream definitions of both exact chain predicates and the finite Jones polynomial.

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesFractionalQuarticNorms)
~~~

Codex assisted with the formalization.
