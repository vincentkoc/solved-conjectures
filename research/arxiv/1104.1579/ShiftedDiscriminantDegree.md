# Discriminants of shifted Jones polynomials

Fix a degree \(n\ge2\) and a finite set \(A\) of nonnegative integers. For odd \(t\), write \(f_{t,a}=X^n+\cdots+X+2(2^{t+2a}+1)/3\) and \(D_{t,a}=\operatorname{disc}(f_{t,a})\). Let \(L_t\) be the splitting field over \(\mathbb Q\) of their product. The following statements are unconditional.

- For every sufficiently large odd \(t\), \(2^{|A|-1}\) divides \([L_t:\mathbb Q]\), with natural subtraction when \(A\) is empty. For every anchor \(a\in A\), the products \(D_{t,a}D_{t,b}\) for \(b\in A\setminus\{a\}\) are independent modulo rational squares.
- For a set of relative density one among odd exponents, **all** the \(D_{t,a}\) are independent modulo squares. Their quadratic resolvents have joint degree \(2^{|A|}\), and this number divides \([L_t:\mathbb Q]\). The fraction of exceptional counters \(j=(t-1)/2\) in an interval of length \(N\) tends to zero uniformly in its starting point.
- If \(n\equiv2\) or \(3\pmod4\), these full-rank conclusions hold for **every sufficiently large odd exponent**. [Actual degree and density](CunninghamJonesActualDiscriminantDegree.lean) · [Anchored products](CunninghamJonesAnchoredDiscriminantRank.lean) · [Sign classification](CunninghamJonesNegativeDiscriminantSigns.lean)

The conclusions concern the quadratic information in the original splitting fields. The full product of symmetric groups in arbitrary degree still requires a specialization input in the earlier notebook result. The integer first- and second-kind chain conjectures remain open. [Conditional full action](ShiftedSplittingFields.md) · [Degree two](UnconditionalQuadraticShifts.md) · [Jones, Conjecture 4.1](https://arxiv.org/pdf/1104.1579#page=7) · [Pinned Cunningham declarations](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/1104.1579/CunninghamChain.lean)

## Discriminants as polynomials in the parameter

Replace \(2^t\) by an indeterminate \(u\). The signed resultant of \(f\) and its derivative agrees with mathlib's discriminant on these monic polynomials. In one shift its parameter polynomial has degree \(n-1\) and leading coefficient
\[
  (-1)^{n(n-1)/2}n^n(2/3)^{n-1}\,4^{a(n-1)}.
\]
Over \(\mathbb C\) it splits as a constant times one linear factor for each critical point of \(1+X+\cdots+X^n\). The critical points are simple and the critical values distinct. The smallest shift in a nonempty bank has a critical value whose positive dyadic dilations avoid every larger shift's critical values. Consequently the bank product has a simple zero. [Resultant](CunninghamJonesParameterDiscriminant.lean) · [Critical factors](CunninghamJonesCriticalDiscriminantProduct.lean) · [Simple zero](CunninghamJonesPrivateDiscriminantRoot.lean)

For a nonempty even-sized bank the degree is even and the leading coefficient is a rational square. A simple zero excludes a polynomial square. The polynomial part of the square root at infinity then excludes integer square values at all sufficiently large integer inputs. The actual odd Jones exponents give integral discriminants. At a negative leading sign, an odd-sized product is eventually negative, which excludes all remaining relations directly. [Bank degree](CunninghamJonesDiscriminantBankShape.lean) · [Even relations](CunninghamJonesEvenDiscriminantRelations.lean) · [Polynomial square gap](CunninghamJonesIntegralSquareGaps.lean)

## Why the exceptional exponents have density zero

Take a gap \(d>\max A\) in the counter \(j\). Two exceptional starts \(j,j+d\) would give square products on disjoint shift subsets. After a finite threshold both subsets must have odd size. Translating the second subset by \(d\) and multiplying would produce a square product on a nonempty even-sized subset at the first start. For any finite upper bound on \(d\), one threshold rules out all such pairs. Translating the late exceptional starts by \(0,G,\ldots,(K-1)G\), with \(G=1+\max A\), now gives disjoint sets. Their union fits in an interval enlarged by \(KG\). Taking \(K\) arbitrarily large proves the uniform density bound. [Translate argument](CunninghamJonesDiscriminantTranslateSparsity.lean) · [Uniform count](CunninghamJonesSeparatedTranslateCounts.lean)

Over a splitting field the discriminant is the square of the product of differences between the indexed roots, up to the choice of ordering. The formal argument includes repeated roots. Each discriminant resolvent therefore splits in the original common splitting field. Independent square classes give the exact degree of their multiquadratic extension and the tower law gives the divisibility statement. [Split discriminants](CunninghamJonesSquareInSplittingField.lean) · [Field degree](CunninghamJonesDiscriminantFieldDivisor.lean)

A separate finite check tested shifts \(0,1,3\), every degree from 2 through 12 and the 101 positive odd exponents through 201. The only square subproduct found was the known two-quadratic collision at \(n=2,t=1\), on shifts \(0,3\). The check evaluated integer discriminants from \((X-1)f_{t,a}=X^{n+1}+(c-1)X-c\), where \(c=f_{t,a}(0)\).

Lean 4.33.1 rebuilt and independently kernel-replayed 60 notebook modules. The generated audit compared the field theorem and both canonical chain predicates on the pinned sources and printed axioms for 77 named declarations. Two of the 204 axiom reports were axiom-free. The others used only `propext`, `Classical.choice`, and `Quot.sound`. All 282 recursively resolved upstream sources matched the DeepMind revision.

Live duplicate checks covered the [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/4755), [statement PR](https://github.com/google-deepmind/formal-conjectures/pull/4770), [Left to Solve](https://lefttosolve.com/api/solved?source=deepmind) and [Open Math Agents](https://github.com/lefttosolve2/open-math-agents).

~~~sh
runner="$PWD/scripts/replay-research"
(cd "$FC" && lake env python3 "$runner" CunninghamJonesActualDiscriminantDegree)
~~~

Codex assisted with the formalization.
